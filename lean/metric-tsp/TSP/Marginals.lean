module
public import TSP.Graph
public import TSP.Rates
@[expose] public section
noncomputable section
open Finset
namespace TSP.Graph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (z : Rates (Fintype.card V))

def MatchingFeasible (x : E → ℝ) :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, G.deg x v ≤ 1) ∧
  ∀ S : Finset V, Odd S.card → 2 * (∑ e ∈ G.inside S, x e) ≤ (S.card : ℝ)-1

def Matching (M : Finset E) := (∑ e, bit M e) = z.m ∧ ∀ v, G.deg (bit M) v ≤ 1

def TreeFeasible (x : E → ℝ) :=
  (∀ e, 0 ≤ x e) ∧ (∑ e, x e) = (Fintype.card V : ℝ)-1 ∧
  ∀ S, Proper S → (∑ e ∈ G.inside S, x e) ≤ (S.card : ℝ)-1

def mix (s : ℝ) (M : Finset E) (e : E) := s + (1-s)*bit M e

omit [DecidableEq E] in
theorem matching_feasible (g : G.DegreeCut) (hr : z.r = ↑(Fintype.card V % 2)) :
    G.MatchingFeasible (fun _ => z.p) ∧ (∑ _ : E, z.p) = z.m := by
  have hq := g.regular
  unfold Quartic at hq
  have htot : (∑ _ : E, z.p) = z.m := by
    simp [G.edge_count hq,z.matchRate]
  refine ⟨⟨fun _ => z.prob.1,fun v => ?_,?_⟩,htot⟩
  · simpa [deg,hq] using z.prob.2
  intro S ho
  by_cases h : S = univ
  · subst S
    rw [card_univ] at ho ⊢
    have h1 : z.r = 1 := by rw [hr, Nat.odd_iff.mp ho]; norm_num
    simp only [inside, mem_univ, and_self, filter_true, htot]
    linarith [z.pairs]
  have he : S.Nonempty := card_pos.mp (by rw [Nat.odd_iff] at ho; omega)
  have hc : (4:ℝ) ≤ (G.cut S).card := by exact_mod_cast g.connected S ⟨he,h⟩
  have hi := G.handshake S (fun _ => 1)
  simp [deg,hq] at hi
  simp
  nlinarith [mul_le_mul_of_nonneg_right z.prob.2 (Nat.cast_nonneg (G.inside S).card : (0:ℝ) ≤ _)]

omit [Fintype V] in
theorem mix_deg (g : G.Quartic) (s : ℝ) (M : Finset E) (v : V) :
    G.deg (mix s M) v = 4*s + (1-s)*G.deg (bit M) v := by
  unfold Quartic at g
  simp [deg,mix,sum_add_distrib,← mul_sum,g]

theorem missed {M} (h : G.Matching z M) (v : V) :
    1 - G.deg (bit M) v ≤ z.r := by
  have ht := G.total_deg (bit M)
  rw [h.1] at ht
  have hh := single_le_sum (s := univ) (f := fun u => 1 - G.deg (bit M) u)
    (fun u _ => sub_nonneg.mpr (h.2 u)) (mem_univ v)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  linarith [z.pairs]

theorem tree_feasible (g : G.DegreeCut) {M} (hm : G.Matching z M) :
    G.TreeFeasible (mix z.s M) := by
  have hs := z.range_s
  have hq := g.regular
  have ht : (∑ e, mix z.s M e) = (Fintype.card V : ℝ)-1 := by
    simp [mix,sum_add_distrib,← mul_sum,hm.1,G.edge_count hq,z.total]
  refine ⟨fun e => ?_,ht,?_⟩
  · unfold mix bit; split <;> linarith
  intro S hS
  by_cases h : ∃ v, S = {v}
  · obtain ⟨v,rfl⟩ := h
    have hi : G.inside {v} = ∅ := by
      ext e; simp [inside]; grind [loopless]
    simp [hi]
  by_cases hc : ∃ v, S = {v}ᶜ
  · obtain ⟨v,rfl⟩ := hc
    have hv : 1 ≤ G.deg (mix z.s M) v := by
      rw [G.mix_deg hq]
      have hp : 0 ≤ G.deg (bit M) v := sum_nonneg fun _ _ => by unfold bit; split <;> norm_num
      have hm' := G.missed z hm v
      by_cases hb : G.deg (bit M) v = 0
      · rw [hb]; linarith
      have he : 1 ≤ G.deg (bit M) v := by
        unfold deg bit at hb ⊢
        simp only [← sum_filter, sum_const,nsmul_eq_mul,mul_one] at hb ⊢
        norm_cast at hb ⊢
        omega
      nlinarith [hm.2 v]
    have hi := G.handshake ({v}ᶜ) (mix z.s M)
    rw [G.cut_compl, ← show G.starAt v = G.cut {v} from rfl] at hi
    have hu := G.total_deg (mix z.s M)
    rw [ht, ← sum_add_sum_compl {v}, sum_singleton] at hu
    have hn := card_add_card_compl ({v} : Finset V)
    rw [card_singleton] at hn
    have hn' : (1:ℝ) + (({v}ᶜ : Finset V).card : ℝ) = Fintype.card V := by exact_mod_cast hn
    change _ = _ + G.deg (mix z.s M) v at hi
    linarith
  push Not at h hc
  have hc' : (6:ℝ) ≤ (G.cut S).card := by exact_mod_cast g.large S hS h hc
  have hu : ∑ v ∈ S, G.deg (mix (1/3) M) v ≤ (S.card : ℝ)*2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v _
    rw [G.mix_deg hq]
    linarith [hm.2 v]
  have hl : 2 ≤ ∑ e ∈ G.cut S, mix (1/3) M e := by
    have hb : 2 ≤ ∑ _ ∈ G.cut S, (1/3:ℝ) := by simp; linarith
    apply hb.trans (sum_le_sum ?_)
    intro e _
    unfold mix bit; split <;> norm_num
  apply le_trans (b := ∑ e ∈ G.inside S, mix (1/3) M e)
  · apply sum_le_sum; intro e _; unfold mix bit; split <;> linarith
  linarith [G.handshake S (mix (1/3) M)]

end TSP.Graph
