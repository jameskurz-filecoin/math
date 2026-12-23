module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

@[expose] public section

/-!
# Layer 1: Closed neighborhoods, dominating sets, packings, and covering lemmas

We work over finite vertex types `[Fintype V] [DecidableEq V]` with a `SimpleGraph V`.
Everything is formulated in terms of `Finset` cardinalities so denominators are only
introduced in the final normalization layer.
-/

namespace Vizing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed neighborhood of a vertex `v` in `G` (decidable). -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

lemma mem_closedNbhd {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ closedNbhd G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNbhd]

lemma self_mem_closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ closedNbhd G v := by
  simp [closedNbhd]

lemma mem_closedNbhd_comm {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    u ∈ closedNbhd G v ↔ v ∈ closedNbhd G u := by
  simp only [mem_closedNbhd, eq_comm, G.adj_comm]

/-- Closed neighborhood of a subset `S ⊆ V`. -/
def closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

lemma mem_closedNbhdSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u : V} :
    u ∈ closedNbhdSet G S ↔ ∃ v ∈ S, u ∈ closedNbhd G v := by
  simp [closedNbhdSet]

lemma subset_closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    S ⊆ closedNbhdSet G S := by
  intro v hv
  exact mem_closedNbhdSet.mpr ⟨v, hv, self_mem_closedNbhd G v⟩

/-- `S` covers (dominates) a target subset `U ⊆ V` using centers anywhere in `V`. -/
def Covers (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) : Prop :=
  U ⊆ closedNbhdSet G S

/-- `S` is a dominating set of `G`. -/
def IsDomSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  Covers G S Finset.univ

/-- Every subset is covered by itself (hence a covering set always exists). -/
lemma covers_self (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Covers G U U :=
  subset_closedNbhdSet G U

/-- `P` is a packing in `G`: distinct elements have disjoint closed neighborhoods. -/
def IsPacking (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (closedNbhd G u) (closedNbhd G v)

/-- Minimum covering number `γ_G(U)` of a target set `U`. -/
noncomputable def gammaSet (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, Covers G S U ∧ S.card = k}

/-- Domination number `γ(G) = γ_G(V)`. -/
noncomputable def gamma (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  gammaSet G Finset.univ

lemma gammaSet_le_card {G : SimpleGraph V} [DecidableRel G.Adj] {S U : Finset V}
    (h : Covers G S U) : gammaSet G U ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

lemma exists_min_cover (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∃ S : Finset V, Covers G S U ∧ S.card = gammaSet G U := by
  have hne : {k : ℕ | ∃ S : Finset V, Covers G S U ∧ S.card = k}.Nonempty :=
    ⟨U.card, U, covers_self G U, rfl⟩
  exact Nat.sInf_mem hne

/-- Maximum packing number `ρ_G(U)` for packings supported in `U`. -/
noncomputable def rhoSet (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset V, P ⊆ U ∧ IsPacking G P ∧ P.card = k}

/-- Packing number `ρ(G) = ρ_G(V)`. -/
noncomputable def rho (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  rhoSet G Finset.univ

lemma card_le_rhoSet {G : SimpleGraph V} [DecidableRel G.Adj] {P U : Finset V}
    (hsub : P ⊆ U) (hP : IsPacking G P) : P.card ≤ rhoSet G U := by
  apply le_csSup
  · refine ⟨U.card, ?_⟩
    rintro k ⟨Q, hQ, _, rfl⟩
    exact Finset.card_le_card hQ
  · exact ⟨P, hsub, hP, rfl⟩

lemma exists_max_packing (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∃ P : Finset V, P ⊆ U ∧ IsPacking G P ∧ P.card = rhoSet G U := by
  have hne : {k : ℕ | ∃ P : Finset V, P ⊆ U ∧ IsPacking G P ∧ P.card = k}.Nonempty :=
    ⟨0, ∅, Finset.empty_subset U, by simp [IsPacking], rfl⟩
  have hbdd : BddAbove {k : ℕ | ∃ P : Finset V, P ⊆ U ∧ IsPacking G P ∧ P.card = k} := by
    refine ⟨U.card, ?_⟩
    rintro k ⟨Q, hQ, _, rfl⟩
    exact Finset.card_le_card hQ
  exact Nat.sSup_mem hne hbdd

/-- Every packing `P ⊆ U` has cardinality at most `γ_G(U)`. -/
lemma packing_le_gammaSet {G : SimpleGraph V} [DecidableRel G.Adj] {P U : Finset V}
    (hsub : P ⊆ U) (hP : IsPacking G P) : P.card ≤ gammaSet G U := by
  obtain ⟨S, hcov, hScard⟩ := exists_min_cover G U
  rw [← hScard]
  -- Each p ∈ P is dominated by some s ∈ S, and distinct p ∈ P require distinct s ∈ S.
  have hmap : ∀ p ∈ P, ∃ s ∈ S, p ∈ closedNbhd G s := fun p hp =>
    mem_closedNbhdSet.mp (hcov (hsub hp))
  choose f hfS hfcov using hmap
  have hinj : ∀ (p₁ : V) (hp₁ : p₁ ∈ P) (p₂ : V) (hp₂ : p₂ ∈ P), f p₁ hp₁ = f p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hdisj := hP p₁ hp₁ p₂ hp₂ hne
    have h1 : f p₁ hp₁ ∈ closedNbhd G p₁ := mem_closedNbhd_comm.mp (hfcov p₁ hp₁)
    have h2 : f p₁ hp₁ ∈ closedNbhd G p₂ := by
      rw [heq]; exact mem_closedNbhd_comm.mp (hfcov p₂ hp₂)
    exact Finset.disjoint_left.mp hdisj h1 h2
  refine Finset.card_le_card_of_injOn (fun p => if hp : p ∈ P then f p hp else p) ?_ ?_
  · intro p hp
    have hp' : p ∈ P := hp
    simpa [hp'] using hfS p hp'
  · intro p₁ hp₁ p₂ hp₂ h
    have hp₁' : p₁ ∈ P := hp₁
    have hp₂' : p₂ ∈ P := hp₂
    simp only [dif_pos hp₁', dif_pos hp₂'] at h
    exact hinj p₁ hp₁' p₂ hp₂' h

lemma rhoSet_le_gammaSet (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    rhoSet G U ≤ gammaSet G U := by
  obtain ⟨P, hsub, hP, hcard⟩ := exists_max_packing G U
  rw [← hcard]
  exact packing_le_gammaSet hsub hP

/--
**Lemma 1 (First covering inequality):** `2 * γ_G(U) ≤ |U| + ρ_G(U)`.
Proof by strong induction on `|U|`: if `U` is a packing then `γ_G(U) ≤ |U| = ρ_G(U)`;
otherwise two distinct elements `u, v ∈ U` share a common dominator `w`, so removing `{u, v}`
drops `|U|` by 2 while increasing `γ_G` by at most 1.
-/
lemma two_mul_gammaSet_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * gammaSet G U ≤ U.card + rhoSet G U := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    by_cases hP : IsPacking G U
    · have h1 : gammaSet G U ≤ U.card := gammaSet_le_card (covers_self G U)
      have h2 : U.card ≤ rhoSet G U := card_le_rhoSet (Finset.Subset.refl U) hP
      omega
    · simp only [IsPacking, not_forall] at hP
      obtain ⟨u, hu, v, hv, huv, hnd⟩ := hP
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨w, hwu, hwv⟩ := hnd
      let U' := (U.erase u).erase v
      have hv' : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      have hcard' : U'.card + 2 = U.card := by
        have h1 : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
        have h2 : U'.card + 1 = (U.erase u).card := Finset.card_erase_add_one hv'
        omega
      have hsub' : U' ⊆ U := (Finset.erase_subset v _).trans (Finset.erase_subset u U)
      have hih := ih U'.card (by omega) U' rfl
      -- Cover U using a minimum cover of U' plus w.
      obtain ⟨S', hcov', hS'⟩ := exists_min_cover G U'
      have hcov : Covers G (insert w S') U := by
        intro x hx
        by_cases hxu : x = u
        · subst hxu
          exact mem_closedNbhdSet.mpr ⟨w, Finset.mem_insert_self w S', mem_closedNbhd_comm.mp hwu⟩
        · by_cases hxv : x = v
          · subst hxv
            exact mem_closedNbhdSet.mpr ⟨w, Finset.mem_insert_self w S', mem_closedNbhd_comm.mp hwv⟩
          · have hx' : x ∈ U' := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
            obtain ⟨s, hs, hxs⟩ := mem_closedNbhdSet.mp (hcov' hx')
            exact mem_closedNbhdSet.mpr ⟨s, Finset.mem_insert_of_mem hs, hxs⟩
      have hgam : gammaSet G U ≤ gammaSet G U' + 1 := by
        calc gammaSet G U ≤ (insert w S').card := gammaSet_le_card hcov
          _ ≤ S'.card + 1 := Finset.card_insert_le w S'
          _ = gammaSet G U' + 1 := by rw [hS']
      have hrho : rhoSet G U' ≤ rhoSet G U := by
        obtain ⟨P', hP'sub, hP'p, hP'c⟩ := exists_max_packing G U'
        rw [← hP'c]
        exact card_le_rhoSet (hP'sub.trans hsub') hP'p
      omega

end Vizing
