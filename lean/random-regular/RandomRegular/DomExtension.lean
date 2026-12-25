module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Dominating-Set Extension Inequality (`RandomRegular.DomExtension`)

Formalizes Proposition 2.3(iii) of Paper 11 (*Two-Point Concentration of the Domination Number
and Exact Vizing's Conjecture for Random Regular Graphs*): on any finite simple graph `H` on
`n = Fintype.card V` vertices and any `1 ≤ t ≤ n`, the counts `X_t = (domSets H t).card` of
dominating `t`-sets satisfy the exact double-counting inequality

  `(n - t + 1) * X_{t - 1} ≤ t * X_t`.

This is the deterministic core powering both monotonicity of `E[X_t]` for `t < n / 2` and the
lower bound `γ(G_{n,d}) ≥ s - 1` in Proposition 4.5 (`(R1a)`).
-/

@[expose] public section

namespace RandomRegular

open Finset

section DomExtension

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed neighborhood $N_H[v] = \{u \in V : u = v \lor H.\mathrm{Adj}\, v\, u\}$. -/
def closedNbhd (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ H.Adj v u)

/-- Closed neighborhood $N_H[S] = \bigcup_{v \in S} N_H[v]$. -/
def closedNbhdSet (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd H)

/-- The family of dominating $t$-subsets of a finite simple graph $H$. -/
def domSets (H : SimpleGraph V) [DecidableRel H.Adj] (t : ℕ) : Finset (Finset V) :=
  (Finset.univ.powersetCard t).filter (fun S => Finset.univ ⊆ closedNbhdSet H S)

lemma closedNbhdSet_mono (H : SimpleGraph V) [DecidableRel H.Adj]
    {S T : Finset V} (hST : S ⊆ T) :
    closedNbhdSet H S ⊆ closedNbhdSet H T :=
  Finset.biUnion_subset_biUnion_of_subset_left (closedNbhd H) hST

/-- **Proposition 2.3(iii) (Dominating-Set Extension Inequality):**
For every finite simple graph `H` on `V` and every `1 ≤ t ≤ Fintype.card V`,
`(Fintype.card V - t + 1) * (domSets H (t - 1)).card ≤ t * (domSets H t).card`. -/
theorem domSets_extension_ineq (H : SimpleGraph V) [DecidableRel H.Adj]
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card V) :
    (Fintype.card V - t + 1) * (domSets H (t - 1)).card ≤ t * (domSets H t).card := by
  -- Double count pairs (S, T) ∈ domSets H (t - 1) × domSets H t with S ⊆ T.
  have hlower :
      (Fintype.card V - t + 1) * (domSets H (t - 1)).card ≤
        ∑ S ∈ domSets H (t - 1), ((domSets H t).filter (fun T => S ⊆ T)).card := by
    calc (Fintype.card V - t + 1) * (domSets H (t - 1)).card
        = ∑ _S ∈ domSets H (t - 1), (Fintype.card V - t + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ domSets H (t - 1), ((domSets H t).filter (fun T => S ⊆ T)).card := by
            apply Finset.sum_le_sum
            intro S hS
            simp only [domSets, Finset.mem_filter, Finset.mem_powersetCard] at hS
            rcases hS with ⟨⟨_, hScard⟩, hSdom⟩
            -- Map each v ∈ univ \ S to insert v S.
            have hinj : Set.InjOn (fun v : V => insert v S) ((Finset.univ \ S : Finset V) : Set V) := by
              intro v hv w hw hvw
              simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv hw
              dsimp only at hvw
              have hv_mem : v ∈ insert w S := hvw ▸ Finset.mem_insert_self v S
              rcases Finset.mem_insert.mp hv_mem with rfl | hvS
              · rfl
              · exact absurd hvS hv
            have himg :
                (Finset.univ \ S).image (fun v => insert v S) ⊆
                  (domSets H t).filter (fun T => S ⊆ T) := by
              intro T hT
              rcases Finset.mem_image.mp hT with ⟨v, hv, rfl⟩
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
              simp only [domSets, Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.subset_insert v S⟩
              · rw [Finset.card_insert_of_notMem hv, hScard]
                omega
              · exact Finset.Subset.trans hSdom (closedNbhdSet_mono H (Finset.subset_insert v S))
            have hcard_sdiff : (Finset.univ \ S).card = Fintype.card V - t + 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
              omega
            calc Fintype.card V - t + 1
                = (Finset.univ \ S).card := hcard_sdiff.symm
              _ = ((Finset.univ \ S).image (fun v => insert v S)).card :=
                    (Finset.card_image_of_injOn hinj).symm
              _ ≤ ((domSets H t).filter (fun T => S ⊆ T)).card :=
                    Finset.card_le_card himg
  have hswap :
      ∑ S ∈ domSets H (t - 1), ((domSets H t).filter (fun T => S ⊆ T)).card =
        ∑ T ∈ domSets H t, ((domSets H (t - 1)).filter (fun S => S ⊆ T)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hupper :
      ∑ T ∈ domSets H t, ((domSets H (t - 1)).filter (fun S => S ⊆ T)).card ≤
        t * (domSets H t).card := by
    calc ∑ T ∈ domSets H t, ((domSets H (t - 1)).filter (fun S => S ⊆ T)).card
        ≤ ∑ _T ∈ domSets H t, t := by
            apply Finset.sum_le_sum
            intro T hT
            simp only [domSets, Finset.mem_filter, Finset.mem_powersetCard] at hT
            rcases hT with ⟨⟨_, hTcard⟩, _⟩
            have hsub :
                (domSets H (t - 1)).filter (fun S => S ⊆ T) ⊆ T.powersetCard (t - 1) := by
              intro S hS
              simp only [domSets, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
              exact ⟨hS.2, hS.1.1.2⟩
            calc ((domSets H (t - 1)).filter (fun S => S ⊆ T)).card
                ≤ (T.powersetCard (t - 1)).card := Finset.card_le_card hsub
              _ = T.card.choose (t - 1) := Finset.card_powersetCard (t - 1) T
              _ = t.choose (t - 1) := by rw [hTcard]
              _ = t := by
                    cases t with
                    | zero => omega
                    | succ k => simp [Nat.choose_succ_self_right]
      _ = t * (domSets H t).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Monotonicity corollary: for `1 ≤ t` and `2 * t ≤ Fintype.card V + 1`,
`(domSets H (t - 1)).card ≤ (domSets H t).card`. -/
theorem domSets_card_mono (H : SimpleGraph V) [DecidableRel H.Adj]
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ Fintype.card V + 1) :
    (domSets H (t - 1)).card ≤ (domSets H t).card := by
  have htn : t ≤ Fintype.card V := by omega
  have hext := domSets_extension_ineq H ht1 htn
  have hcoeff : t ≤ Fintype.card V - t + 1 := by omega
  have hmul : t * (domSets H (t - 1)).card ≤ t * (domSets H t).card :=
    le_trans (Nat.mul_le_mul_right _ hcoeff) hext
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end DomExtension

end RandomRegular
