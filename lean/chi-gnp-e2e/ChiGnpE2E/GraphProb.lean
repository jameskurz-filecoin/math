module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

/-!
# Exact Finite Random-Graph Probability Spaces `G(n, p)` and `G(n, m)`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Foundation module (Milestone 1) for the end-to-end Lean 4.37.0 formalization of Paper 13
(*Sharp Concentration of the Chromatic Number of Random Graphs up to the Lottery Onset
`p = 2 / ln n`*).

Defines exact finite probability spaces on native Mathlib `SimpleGraph (Fin n)`:
- `edgePairs n`: all `n.choose 2` non-diagonal unordered pairs on `Fin n`.
- `gnpWeight`, `gnpExp`, `gnpProb`, `gnpCov`, `gnpVar`: the Erdős–Rényi model `G(n, p)`.
- `graphsWithEdges`, `gnmExp`, `gnmProb`: the uniform `m`-edge model `G(n, m)`.

Proves the complete finite probability calculus:
- Exact normalization (`gnpProb_univ = 1`), bounds, complement, and union bound.
- Exact Binomial edge-count law (`gnpProb_edgeCard_eq`) and exact conditioning decomposition
  `G(n, p)` into `G(n, m)` (`gnpProb_eq_sum_gnmProb`, `gnpExp_eq_sum_gnmExp`).
- Exact Markov and Paley–Zygmund inequalities in both `G(n, p)` and `G(n, m)`.
- Exact cylinder probabilities for fixed present/absent edge sets (`gnpProb_sub_edges`,
  `gnmProb_sub_edges`).
- Full functional and event-level **Harris–FKG inequality** (`harris_fkg_exp_increasing`,
  `harris_fkg_exp_decreasing`, `harris_fkg_increasing`, `harris_fkg_decreasing`) proved by
  elementary induction over the edge set.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped Classical

/-! ### Part 1: Canonical Edge Universe and Powerset Equivalence -/

/-- All non-diagonal unordered pairs of vertices in `Fin n` (the edge set of `K_n`). -/
noncomputable def edgePairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

theorem mem_edgePairs_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ edgePairs n ↔ ¬ e.IsDiag := by
  simp [edgePairs]

theorem edgeFinset_subset_edgePairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset ⊆ edgePairs n := by
  intro e he
  exact mem_edgePairs_iff.mpr (G.not_isDiag_of_mem_edgeFinset he)

theorem card_edgePairs (n : ℕ) : (edgePairs n).card = n.choose 2 := by
  simpa [edgePairs] using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

theorem card_edgeFinset_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card ≤ n.choose 2 := by
  simpa using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))

/-- Construct a `SimpleGraph (Fin n)` from a `Finset` of unordered pairs. -/
def graphOfFinset {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

theorem edgeFinset_graphOfFinset {n : ℕ} {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) :
    (graphOfFinset E).edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, graphOfFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Finset.mem_coe]
  exact ⟨fun h => h.1, fun he => ⟨he, mem_edgePairs_iff.mp (hE he)⟩⟩

theorem graphOfFinset_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphOfFinset G.edgeFinset = G := by
  simp [graphOfFinset, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

/-- Equivalence between `SimpleGraph (Fin n)` and subsets of `edgePairs n`. -/
noncomputable def simpleGraphEquivPowerset (n : ℕ) :
    SimpleGraph (Fin n) ≃ {E : Finset (Sym2 (Fin n)) // E ∈ (edgePairs n).powerset} where
  toFun G := ⟨G.edgeFinset, Finset.mem_powerset.mpr (edgeFinset_subset_edgePairs G)⟩
  invFun E := graphOfFinset E.1
  left_inv G := graphOfFinset_edgeFinset G
  right_inv E := Subtype.ext (edgeFinset_graphOfFinset (Finset.mem_powerset.mp E.2))

/-- Transport a sum over `SimpleGraph (Fin n)` to a sum over `(edgePairs n).powerset`. -/
theorem sum_simpleGraph_eq_sum_powerset {n : ℕ} (f : SimpleGraph (Fin n) → ℝ) :
    ∑ G : SimpleGraph (Fin n), f G
      = ∑ E ∈ (edgePairs n).powerset, f (graphOfFinset E) := by
  rw [← Finset.sum_attach (edgePairs n).powerset]
  refine Fintype.sum_equiv (simpleGraphEquivPowerset n) _ _ fun G => ?_
  simp [simpleGraphEquivPowerset, graphOfFinset_edgeFinset]

/-! ### Part 2: Bernoulli Product Measures on Powerset Lattices -/

/-- Bernoulli product weight `p^|T| * (1 - p)^(|S| - |T|)` on subsets `T ⊆ S`. -/
def bernoulliWeight {α : Type*} (S : Finset α) (p : ℝ) (T : Finset α) : ℝ :=
  p ^ T.card * (1 - p) ^ (S.card - T.card)

/-- Expectation over `S.powerset` under `bernoulliWeight S p`. -/
def powersetExp {α : Type*} (S : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, bernoulliWeight S p T * f T

theorem bernoulliWeight_nonneg {α : Type*} (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset α) :
    0 ≤ bernoulliWeight S p T := by
  unfold bernoulliWeight
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

/-- Splitting `powersetExp (insert a S)` into subsets excluding `a` and subsets containing `a`. -/
theorem powersetExp_insert {α : Type*} [DecidableEq α] {a : α} {S : Finset α} (ha : a ∉ S)
    (p : ℝ) (f : Finset α → ℝ) :
    powersetExp (insert a S) p f
      = (1 - p) * powersetExp S p f + p * powersetExp S p (fun T => f (insert a T)) := by
  unfold powersetExp bernoulliWeight
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image, Finset.mul_sum, Finset.mul_sum]
    · congr 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hcard : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hcard, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haT,
          Nat.succ_sub_succ_eq_sub, pow_succ]
        ring
    · intro T₁ hT₁ T₂ hT₂ heq
      have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁) h)
      have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂) h)
      have := congrArg (fun U => U.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
  · rw [Finset.disjoint_left]
    intro T hT hTimg
    rcases Finset.mem_image.mp hTimg with ⟨U, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))

/-- Normalization: `∑_{T ⊆ S} p^|T| (1 - p)^(|S| - |T|) = 1`. -/
theorem sum_bernoulliWeight {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ) :
    ∑ T ∈ S.powerset, bernoulliWeight S p T = 1 := by
  have h : powersetExp S p (fun _ => 1) = 1 := by
    induction S using Finset.induction_on with
    | empty => simp [powersetExp, bernoulliWeight]
    | @insert a S ha ih =>
      rw [powersetExp_insert ha, ih]
      ring
  simpa [powersetExp] using h

/-- Cylinder probability on `S.powerset`: requiring `A ⊆ T` and `Disjoint B T` yields `p^|A| (1-p)^|B|`. -/
theorem sum_bernoulliWeight_cylinder {α : Type*} [DecidableEq α] (S A B : Finset α) (p : ℝ)
    (hA : A ⊆ S) (hB : B ⊆ S) (hAB : Disjoint A B) :
    ∑ T ∈ S.powerset.filter (fun T => A ⊆ T ∧ Disjoint B T), bernoulliWeight S p T
      = p ^ A.card * (1 - p) ^ B.card := by
  let R := S \ (A ∪ B)
  have hdisj_AR : Disjoint A R :=
    Finset.disjoint_sdiff.mono_left Finset.subset_union_left
  have hdisj_BR : Disjoint B R :=
    Finset.disjoint_sdiff.mono_left Finset.subset_union_right
  have hcard_S : S.card = A.card + B.card + R.card := by
    have hAB_sub : A ∪ B ⊆ S := Finset.union_subset hA hB
    have h1 : R.card + (A ∪ B).card = S.card := Finset.card_sdiff_add_card_eq_card hAB_sub
    rw [Finset.card_union_of_disjoint hAB] at h1
    omega
  have hbij :
      ∑ T ∈ S.powerset.filter (fun T => A ⊆ T ∧ Disjoint B T), bernoulliWeight S p T
        = ∑ U ∈ R.powerset, bernoulliWeight S p (A ∪ U) := by
    refine (Finset.sum_nbij (fun U => A ∪ U) ?_ ?_ ?_ ?_).symm
    · intro U hU
      have hUR : U ⊆ R := Finset.mem_powerset.mp hU
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset hA (hUR.trans Finset.sdiff_subset),
        Finset.subset_union_left, ?_⟩
      rw [Finset.disjoint_union_right]
      exact ⟨hAB.symm, hdisj_BR.mono_right hUR⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      dsimp only at heq
      have hU₁R : U₁ ⊆ R := Finset.mem_powerset.mp (Finset.mem_coe.mp hU₁)
      have hU₂R : U₂ ⊆ R := Finset.mem_powerset.mp (Finset.mem_coe.mp hU₂)
      have h1 : Disjoint A U₁ := hdisj_AR.mono_right hU₁R
      have h2 : Disjoint A U₂ := hdisj_AR.mono_right hU₂R
      ext x
      constructor
      · intro hx
        have hx' : x ∈ A ∪ U₂ := heq ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hx' with hxA | hxU₂
        · exact (Finset.disjoint_left.mp h1 hxA hx).elim
        · exact hxU₂
      · intro hx
        have hx' : x ∈ A ∪ U₁ := heq.symm ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hx' with hxA | hxU₁
        · exact (Finset.disjoint_left.mp h2 hxA hx).elim
        · exact hxU₁
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
      rcases hT with ⟨hTS, hAT, hBT⟩
      refine ⟨T \ A, Finset.mem_coe.mpr ?_, Finset.union_sdiff_of_subset hAT⟩
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_sdiff]
      refine ⟨hTS hx.1, ?_⟩
      intro hxAB
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact hx.2 hxA
      · exact Finset.disjoint_left.mp hBT hxB hx.1
    · intro U _
      rfl
  rw [hbij]
  have hterm :
      ∑ U ∈ R.powerset, bernoulliWeight S p (A ∪ U)
        = (p ^ A.card * (1 - p) ^ B.card) * ∑ U ∈ R.powerset, bernoulliWeight R p U := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUR : U ⊆ R := Finset.mem_powerset.mp hU
    have hAU : Disjoint A U := hdisj_AR.mono_right hUR
    have hcard_AU : (A ∪ U).card = A.card + U.card := Finset.card_union_of_disjoint hAU
    have hcard_U : U.card ≤ R.card := Finset.card_le_card hUR
    have hsub : S.card - (A ∪ U).card = B.card + (R.card - U.card) := by omega
    unfold bernoulliWeight
    rw [hsub, hcard_AU, pow_add, pow_add]
    ring
  rw [hterm, sum_bernoulliWeight, mul_one]

/-- **Functional Harris–FKG Inequality on `S.powerset`:**
For any `p ∈ [0, 1]` and any two functions `f, g : Finset α → ℝ` monotone on `S.powerset`,
`E[f] * E[g] ≤ E[f * g]`. -/
theorem harris_fkg_powerset {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f g : Finset α → ℝ)
    (hf : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → f T₁ ≤ f T₂)
    (hg : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → g T₁ ≤ g T₂) :
    powersetExp S p f * powersetExp S p g ≤ powersetExp S p (fun T => f T * g T) := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    simp [powersetExp, bernoulliWeight]
  | @insert a S ha ih =>
    have hf0 : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → f T₁ ≤ f T₂ :=
      fun T₁ h₁ T₂ h₂ hsub =>
        hf T₁ (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h₁).trans (Finset.subset_insert a S)))
          T₂ (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h₂).trans (Finset.subset_insert a S)))
          hsub
    have hg0 : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → g T₁ ≤ g T₂ :=
      fun T₁ h₁ T₂ h₂ hsub =>
        hg T₁ (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h₁).trans (Finset.subset_insert a S)))
          T₂ (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h₂).trans (Finset.subset_insert a S)))
          hsub
    have hf1 : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → f (insert a T₁) ≤ f (insert a T₂) :=
      fun T₁ h₁ T₂ h₂ hsub =>
        hf (insert a T₁)
          (Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp h₁)))
          (insert a T₂)
          (Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp h₂)))
          (Finset.insert_subset_insert a hsub)
    have hg1 : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, T₁ ⊆ T₂ → g (insert a T₁) ≤ g (insert a T₂) :=
      fun T₁ h₁ T₂ h₂ hsub =>
        hg (insert a T₁)
          (Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp h₁)))
          (insert a T₂)
          (Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp h₂)))
          (Finset.insert_subset_insert a hsub)
    have hih0 := ih f g hf0 hg0
    have hih1 := ih (fun T => f (insert a T)) (fun T => g (insert a T)) hf1 hg1
    have hEf : powersetExp S p f ≤ powersetExp S p (fun T => f (insert a T)) := by
      refine Finset.sum_le_sum fun T hT => ?_
      refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg S hp0 hp1 T)
      exact hf T
        (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans (Finset.subset_insert a S)))
        (insert a T)
        (Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hT)))
        (Finset.subset_insert a T)
    have hEg : powersetExp S p g ≤ powersetExp S p (fun T => g (insert a T)) := by
      refine Finset.sum_le_sum fun T hT => ?_
      refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg S hp0 hp1 T)
      exact hg T
        (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans (Finset.subset_insert a S)))
        (insert a T)
        (Finset.mem_powerset.mpr (Finset.insert_subset_insert a (Finset.mem_powerset.mp hT)))
        (Finset.subset_insert a T)
    rw [powersetExp_insert ha p f, powersetExp_insert ha p g,
      powersetExp_insert ha p (fun T => f T * g T)]
    have h1p : 0 ≤ 1 - p := by linarith
    have hstep1 :
        (1 - p) * (powersetExp S p f * powersetExp S p g)
          + p * (powersetExp S p (fun T => f (insert a T)) *
              powersetExp S p (fun T => g (insert a T)))
        ≤ (1 - p) * powersetExp S p (fun T => f T * g T)
          + p * powersetExp S p (fun T => f (insert a T) * g (insert a T)) :=
      add_le_add (mul_le_mul_of_nonneg_left hih0 h1p) (mul_le_mul_of_nonneg_left hih1 hp0)
    have hstep2 :
        0 ≤ p * (1 - p) *
          (powersetExp S p (fun T => f (insert a T)) - powersetExp S p f) *
          (powersetExp S p (fun T => g (insert a T)) - powersetExp S p g) := by
      have hf_diff : 0 ≤ powersetExp S p (fun T => f (insert a T)) - powersetExp S p f :=
        sub_nonneg.mpr hEf
      have hg_diff : 0 ≤ powersetExp S p (fun T => g (insert a T)) - powersetExp S p g :=
        sub_nonneg.mpr hEg
      positivity
    linarith

/-! ### Part 3: `G(n, p)` Definitions and Basic Probability Calculus -/

/-- Exact probability weight of a graph `G : SimpleGraph (Fin n)` under `G(n, p)`. -/
noncomputable def gnpWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)

/-- Exact expectation under `G(n, p)`. -/
noncomputable def gnpExp (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), gnpWeight n p G * f G

/-- Exact event probability under `G(n, p)`. -/
noncomputable def gnpProb (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter E, gnpWeight n p G

/-- Exact covariance under `G(n, p)`. -/
noncomputable def gnpCov (n : ℕ) (p : ℝ) (f g : SimpleGraph (Fin n) → ℝ) : ℝ :=
  gnpExp n p (fun G => (f G - gnpExp n p f) * (g G - gnpExp n p g))

/-- Exact variance under `G(n, p)`. -/
noncomputable def gnpVar (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  gnpCov n p f f

theorem gnpWeight_eq_bernoulliWeight {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n)) :
    gnpWeight n p G = bernoulliWeight (edgePairs n) p G.edgeFinset := by
  simp [gnpWeight, bernoulliWeight, card_edgePairs]

theorem gnpExp_eq_powersetExp {n : ℕ} (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p f = powersetExp (edgePairs n) p (fun E => f (graphOfFinset E)) := by
  unfold gnpExp powersetExp
  rw [sum_simpleGraph_eq_sum_powerset]
  refine Finset.sum_congr rfl fun E hE => ?_
  rw [gnpWeight_eq_bernoulliWeight, edgeFinset_graphOfFinset (Finset.mem_powerset.mp hE)]

theorem gnpWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : SimpleGraph (Fin n)) :
    0 ≤ gnpWeight n p G := by
  rw [gnpWeight_eq_bernoulliWeight]
  exact bernoulliWeight_nonneg _ hp0 hp1 _

theorem gnpProb_eq_exp_indicator {n : ℕ} (p : ℝ) (E : SimpleGraph (Fin n) → Prop) :
    gnpProb n p E = gnpExp n p (fun G => if E G then (1 : ℝ) else 0) := by
  unfold gnpProb gnpExp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => by
    by_cases hE : E G <;> simp [hE]

theorem gnpProb_univ (n : ℕ) (p : ℝ) :
    gnpProb n p (fun _ => True) = 1 := by
  rw [gnpProb_eq_exp_indicator]
  simp only [↓reduceIte, gnpExp_eq_powersetExp]
  simpa [powersetExp] using sum_bernoulliWeight (edgePairs n) p

theorem sum_gnpWeight (n : ℕ) (p : ℝ) :
    ∑ G : SimpleGraph (Fin n), gnpWeight n p G = 1 := by
  simpa [gnpProb] using gnpProb_univ n p

theorem gnpProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : SimpleGraph (Fin n) → Prop) :
    0 ≤ gnpProb n p E :=
  Finset.sum_nonneg fun G _ => gnpWeight_nonneg hp0 hp1 G

theorem gnpProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : SimpleGraph (Fin n) → Prop} (h : ∀ G, E₁ G → E₂ G) :
    gnpProb n p E₁ ≤ gnpProb n p E₂ := by
  unfold gnpProb
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun G _ _ => gnpWeight_nonneg hp0 hp1 G)
  intro G hG
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
  exact h G hG

theorem gnpProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : SimpleGraph (Fin n) → Prop) :
    gnpProb n p E ≤ 1 := by
  calc
    gnpProb n p E ≤ gnpProb n p (fun _ => True) := gnpProb_mono hp0 hp1 (fun _ _ => trivial)
    _ = 1 := gnpProb_univ n p

theorem gnpProb_compl {n : ℕ} (p : ℝ) (E : SimpleGraph (Fin n) → Prop) :
    gnpProb n p (fun G => ¬ E G) = 1 - gnpProb n p E := by
  have hsum : gnpProb n p E + gnpProb n p (fun G => ¬ E G) = 1 := by
    unfold gnpProb
    rw [Finset.sum_filter_add_sum_filter_not]
    exact sum_gnpWeight n p
  linarith

theorem gnpProb_union_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : SimpleGraph (Fin n) → Prop) :
    gnpProb n p (fun G => E₁ G ∨ E₂ G) ≤ gnpProb n p E₁ + gnpProb n p E₂ := by
  rw [gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator]
  unfold gnpExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun G _ => ?_
  have hw := gnpWeight_nonneg hp0 hp1 G
  by_cases h1 : E₁ G <;> by_cases h2 : E₂ G <;> simp [h1, h2]
  linarith

theorem gnpExp_const {n : ℕ} (p c : ℝ) :
    gnpExp n p (fun _ => c) = c := by
  unfold gnpExp
  rw [← Finset.sum_mul, sum_gnpWeight, one_mul]

theorem gnpExp_add {n : ℕ} (p : ℝ) (f g : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p (fun G => f G + g G) = gnpExp n p f + gnpExp n p g := by
  unfold gnpExp
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem gnpExp_mul_const {n : ℕ} (p c : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p (fun G => c * f G) = c * gnpExp n p f := by
  unfold gnpExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => by ring

theorem gnpExp_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : SimpleGraph (Fin n) → ℝ} (hf : ∀ G, 0 ≤ f G) :
    0 ≤ gnpExp n p f :=
  Finset.sum_nonneg fun G _ => mul_nonneg (gnpWeight_nonneg hp0 hp1 G) (hf G)

theorem gnpExp_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : SimpleGraph (Fin n) → ℝ} (h : ∀ G, f G ≤ g G) :
    gnpExp n p f ≤ gnpExp n p g :=
  Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G) (gnpWeight_nonneg hp0 hp1 G)

theorem gnpCov_eq_exp_mul_sub {n : ℕ} (p : ℝ) (f g : SimpleGraph (Fin n) → ℝ) :
    gnpCov n p f g = gnpExp n p (fun G => f G * g G) - gnpExp n p f * gnpExp n p g := by
  unfold gnpCov gnpExp
  have hexp : ∀ G : SimpleGraph (Fin n),
      gnpWeight n p G *
        ((f G - ∑ x, gnpWeight n p x * f x) * (g G - ∑ x, gnpWeight n p x * g x))
      = gnpWeight n p G * (f G * g G)
        - (∑ x, gnpWeight n p x * g x) * (gnpWeight n p G * f G)
        - (∑ x, gnpWeight n p x * f x) * (gnpWeight n p G * g G)
        + ((∑ x, gnpWeight n p x * f x) * (∑ x, gnpWeight n p x * g x)) * gnpWeight n p G := by
    intro G; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_gnpWeight]
  ring

theorem gnpCov_add_left {n : ℕ} (p : ℝ) (f₁ f₂ g : SimpleGraph (Fin n) → ℝ) :
    gnpCov n p (fun G => f₁ G + f₂ G) g = gnpCov n p f₁ g + gnpCov n p f₂ g := by
  rw [gnpCov_eq_exp_mul_sub, gnpCov_eq_exp_mul_sub, gnpCov_eq_exp_mul_sub, gnpExp_add]
  have hmul : gnpExp n p (fun G => (f₁ G + f₂ G) * g G)
      = gnpExp n p (fun G => f₁ G * g G) + gnpExp n p (fun G => f₂ G * g G) := by
    rw [← gnpExp_add]
    refine Finset.sum_congr rfl fun G _ => by ring
  rw [hmul]
  ring

theorem gnpCov_sum_right {n : ℕ} {ι : Type*} (p : ℝ) (s : Finset ι)
    (f : SimpleGraph (Fin n) → ℝ) (g : ι → SimpleGraph (Fin n) → ℝ) :
    gnpCov n p f (fun G => ∑ i ∈ s, g i G) = ∑ i ∈ s, gnpCov n p f (g i) := by
  rw [gnpCov_eq_exp_mul_sub]
  simp_rw [gnpCov_eq_exp_mul_sub, Finset.sum_sub_distrib]
  have h1 : gnpExp n p (fun G => f G * ∑ i ∈ s, g i G)
      = ∑ i ∈ s, gnpExp n p (fun G => f G * g i G) := by
    unfold gnpExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have h2 : gnpExp n p (fun G => ∑ i ∈ s, g i G) = ∑ i ∈ s, gnpExp n p (g i) := by
    unfold gnpExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1, h2, Finset.mul_sum]

theorem gnpVar_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : SimpleGraph (Fin n) → ℝ) :
    0 ≤ gnpVar n p f := by
  unfold gnpVar gnpCov
  exact gnpExp_nonneg hp0 hp1 fun G => by nlinarith

theorem gnpCov_sq_le_var_mul_var {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : SimpleGraph (Fin n) → ℝ) :
    (gnpCov n p f g) ^ 2 ≤ gnpVar n p f * gnpVar n p g := by
  set μf := gnpExp n p f
  set μg := gnpExp n p g
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SimpleGraph (Fin n)))
    (fun G => Real.sqrt (gnpWeight n p G) * (f G - μf))
    (fun G => Real.sqrt (gnpWeight n p G) * (g G - μg))
  have hlhs :
      ∑ G : SimpleGraph (Fin n),
        (Real.sqrt (gnpWeight n p G) * (f G - μf)) *
          (Real.sqrt (gnpWeight n p G) * (g G - μg))
        = gnpCov n p f g := by
    unfold gnpCov gnpExp
    refine Finset.sum_congr rfl fun G _ => ?_
    have hsq := Real.mul_self_sqrt (gnpWeight_nonneg hp0 hp1 G)
    calc
      Real.sqrt (gnpWeight n p G) * (f G - μf) * (Real.sqrt (gnpWeight n p G) * (g G - μg))
          = (Real.sqrt (gnpWeight n p G) * Real.sqrt (gnpWeight n p G)) * ((f G - μf) * (g G - μg)) := by ring
      _ = gnpWeight n p G * ((f G - μf) * (g G - μg)) := by rw [hsq]
  have hrhs1 :
      ∑ G : SimpleGraph (Fin n), (Real.sqrt (gnpWeight n p G) * (f G - μf)) ^ 2
        = gnpVar n p f := by
    unfold gnpVar gnpCov gnpExp
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [mul_pow, Real.sq_sqrt (gnpWeight_nonneg hp0 hp1 G)]
    dsimp only [μf, gnpExp]
    ring
  have hrhs2 :
      ∑ G : SimpleGraph (Fin n), (Real.sqrt (gnpWeight n p G) * (g G - μg)) ^ 2
        = gnpVar n p g := by
    unfold gnpVar gnpCov gnpExp
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [mul_pow, Real.sq_sqrt (gnpWeight_nonneg hp0 hp1 G)]
    dsimp only [μg, gnpExp]
    ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-! ### Part 4: `G(n, m)` Definitions, Binomial Edge Law & Conditioning Decomposition -/

/-- All simple graphs on `Fin n` with exactly `m` edges. -/
noncomputable def graphsWithEdges (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => G.edgeFinset.card = m)

theorem card_graphsWithEdges (n m : ℕ) :
    (graphsWithEdges n m).card = (n.choose 2).choose m := by
  have hbij : (graphsWithEdges n m).card = ((edgePairs n).powersetCard m).card := by
    refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
    · intro G hG
      rw [graphsWithEdges, Finset.mem_filter] at hG
      rw [Finset.mem_powersetCard]
      exact ⟨edgeFinset_subset_edgePairs G, hG.2⟩
    · intro G₁ _ G₂ _ heq
      exact SimpleGraph.edgeFinset_inj.mp heq
    · intro E hE
      rw [Finset.mem_powersetCard] at hE
      refine ⟨graphOfFinset E, ?_, edgeFinset_graphOfFinset hE.1⟩
      rw [graphsWithEdges, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [edgeFinset_graphOfFinset hE.1]; exact hE.2⟩
  rw [hbij, Finset.card_powersetCard, card_edgePairs]

/-- Exact expectation under the uniform `m`-edge random graph `G(n, m)`. -/
noncomputable def gnmExp (n m : ℕ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  (∑ G ∈ graphsWithEdges n m, f G) / ((n.choose 2).choose m : ℝ)

/-- Exact event probability under the uniform `m`-edge random graph `G(n, m)`. -/
noncomputable def gnmProb (n m : ℕ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  (((graphsWithEdges n m).filter E).card : ℝ) / ((n.choose 2).choose m : ℝ)

theorem gnmProb_eq_exp_indicator (n m : ℕ) (E : SimpleGraph (Fin n) → Prop) :
    gnmProb n m E = gnmExp n m (fun G => if E G then (1 : ℝ) else 0) := by
  unfold gnmProb gnmExp
  congr 1
  simp [Finset.sum_boole]

theorem gnmProb_nonneg (n m : ℕ) (E : SimpleGraph (Fin n) → Prop) :
    0 ≤ gnmProb n m E := by
  unfold gnmProb
  positivity

theorem gnmProb_mono (n m : ℕ) {E₁ E₂ : SimpleGraph (Fin n) → Prop} (h : ∀ G, E₁ G → E₂ G) :
    gnmProb n m E₁ ≤ gnmProb n m E₂ := by
  unfold gnmProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card fun G hG => by
    simp only [Finset.mem_filter] at hG ⊢
    exact ⟨hG.1, h G hG.2⟩)

theorem gnmProb_univ {n m : ℕ} (hm : m ≤ n.choose 2) :
    gnmProb n m (fun _ => True) = 1 := by
  unfold gnmProb
  have hpos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  simp [card_graphsWithEdges, ne_of_gt hpos]

theorem gnmProb_le_one {n m : ℕ} (hm : m ≤ n.choose 2) (E : SimpleGraph (Fin n) → Prop) :
    gnmProb n m E ≤ 1 := by
  calc
    gnmProb n m E ≤ gnmProb n m (fun _ => True) := gnmProb_mono n m (fun _ _ => trivial)
    _ = 1 := gnmProb_univ hm

theorem gnmProb_union_le (n m : ℕ) (E₁ E₂ : SimpleGraph (Fin n) → Prop) :
    gnmProb n m (fun G => E₁ G ∨ E₂ G) ≤ gnmProb n m E₁ + gnmProb n m E₂ := by
  rw [gnmProb_eq_exp_indicator, gnmProb_eq_exp_indicator, gnmProb_eq_exp_indicator]
  unfold gnmExp
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => ?_) (Nat.cast_nonneg _)
  by_cases h1 : E₁ G <;> by_cases h2 : E₂ G <;> simp [h1, h2]

/-- Exact Binomial law for the edge count of `G(n, p)`. -/
theorem gnpProb_edgeCard_eq (n m : ℕ) (p : ℝ) :
    gnpProb n p (fun G => G.edgeFinset.card = m)
      = ((n.choose 2).choose m : ℝ) * p ^ m * (1 - p) ^ (n.choose 2 - m) := by
  unfold gnpProb
  trans (∑ _G ∈ graphsWithEdges n m, p ^ m * (1 - p) ^ (n.choose 2 - m))
  · refine Finset.sum_congr (by ext G; simp [graphsWithEdges]) fun G hG => ?_
    rw [graphsWithEdges, Finset.mem_filter] at hG
    simp [gnpWeight, hG.2]
  · rw [Finset.sum_const, nsmul_eq_mul, card_graphsWithEdges]
    ring

/-- Exact conditioning decomposition of `gnpExp` into `gnmExp` over all edge counts `m ≤ C(n, 2)`. -/
theorem gnpExp_eq_sum_gnmExp (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p f
      = ∑ m ∈ Finset.range (n.choose 2 + 1),
          gnpProb n p (fun G => G.edgeFinset.card = m) * gnmExp n m f := by
  unfold gnpExp
  have hpart :
      ∑ G : SimpleGraph (Fin n), gnpWeight n p G * f G
        = ∑ m ∈ Finset.range (n.choose 2 + 1),
            ∑ G ∈ graphsWithEdges n m, gnpWeight n p G * f G := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext G
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, graphsWithEdges,
        Finset.mem_filter, true_and, true_iff]
      exact ⟨G.edgeFinset.card, Nat.lt_succ_of_le (card_edgeFinset_le_choose_two G), rfl⟩
    · intro m₁ _ m₂ _ hne
      change Disjoint (graphsWithEdges n m₁) (graphsWithEdges n m₂)
      rw [Finset.disjoint_left]
      intro G h1 h2
      rw [graphsWithEdges, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ n.choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpos : ((n.choose 2).choose m : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hm_le))
  rw [gnpProb_edgeCard_eq, gnmExp]
  have hpull :
      ∑ G ∈ graphsWithEdges n m, gnpWeight n p G * f G
        = (p ^ m * (1 - p) ^ (n.choose 2 - m)) * ∑ G ∈ graphsWithEdges n m, f G := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [graphsWithEdges, Finset.mem_filter] at hG
    simp [gnpWeight, hG.2]
  rw [hpull]
  field_simp [hpos]

/-- Exact conditioning decomposition of `G(n, p)` probabilities into `G(n, m)` probabilities. -/
theorem gnpProb_eq_sum_gnmProb (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) :
    gnpProb n p E
      = ∑ m ∈ Finset.range (n.choose 2 + 1),
          gnpProb n p (fun G => G.edgeFinset.card = m) * gnmProb n m E := by
  rw [gnpProb_eq_exp_indicator, gnpExp_eq_sum_gnmExp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [gnmProb_eq_exp_indicator]

/-! ### Part 5: Markov and Paley–Zygmund Inequalities in `G(n, p)` and `G(n, m)` -/

/-- Markov's inequality in `G(n, p)`: for `X ≥ 0` and `t > 0`, `P(X ≥ t) ≤ E[X] / t`. -/
theorem gnpExp_markov {n : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    (X : SimpleGraph (Fin n) → ℝ) (hX : ∀ G, 0 ≤ X G) :
    gnpProb n p (fun G => t ≤ X G) ≤ gnpExp n p X / t := by
  rw [le_div_iff₀ ht]
  unfold gnpProb gnpExp
  rw [Finset.sum_mul]
  calc
    ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => t ≤ X G),
        gnpWeight n p G * t
      ≤ ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => t ≤ X G),
          gnpWeight n p G * X G := by
        refine Finset.sum_le_sum fun G hG => ?_
        rw [Finset.mem_filter] at hG
        exact mul_le_mul_of_nonneg_left hG.2 (gnpWeight_nonneg hp0 hp1 G)
    _ ≤ ∑ G : SimpleGraph (Fin n), gnpWeight n p G * X G :=
        Finset.sum_le_univ_sum_of_nonneg fun G =>
          mul_nonneg (gnpWeight_nonneg hp0 hp1 G) (hX G)

/-- Markov's inequality in `G(n, m)`: for `X ≥ 0` and `t > 0`, `P(X ≥ t) ≤ E[X] / t`. -/
theorem gnmExp_markov {n m : ℕ} {t : ℝ} (ht : 0 < t)
    (X : SimpleGraph (Fin n) → ℝ) (hX : ∀ G, 0 ≤ X G) :
    gnmProb n m (fun G => t ≤ X G) ≤ gnmExp n m X / t := by
  rw [le_div_iff₀ ht]
  unfold gnmProb gnmExp
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : (((graphsWithEdges n m).filter (fun G => t ≤ X G)).card : ℝ) * t
      = ∑ _G ∈ (graphsWithEdges n m).filter (fun G => t ≤ X G), t := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  calc
    ∑ _G ∈ (graphsWithEdges n m).filter (fun G => t ≤ X G), t
      ≤ ∑ G ∈ (graphsWithEdges n m).filter (fun G => t ≤ X G), X G :=
        Finset.sum_le_sum fun G hG => (Finset.mem_filter.mp hG).2
    _ ≤ ∑ G ∈ graphsWithEdges n m, X G :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun G _ _ => hX G

/-- Paley–Zygmund inequality in `G(n, p)`: for `X ≥ 0` with `E[X^2] > 0`,
`E[X]^2 / E[X^2] ≤ P(X > 0)`. -/
theorem gnpExp_paley_zygmund {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : SimpleGraph (Fin n) → ℝ) (hX : ∀ G, 0 ≤ X G)
    (hEX2 : 0 < gnpExp n p (fun G => X G ^ 2)) :
    (gnpExp n p X) ^ 2 / gnpExp n p (fun G => X G ^ 2)
      ≤ gnpProb n p (fun G => 0 < X G) := by
  rw [div_le_iff₀ hEX2]
  set S := (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => 0 < X G)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun G => Real.sqrt (gnpWeight n p G))
    (fun G => Real.sqrt (gnpWeight n p G) * X G)
  have hlhs :
      ∑ G ∈ S, Real.sqrt (gnpWeight n p G) * (Real.sqrt (gnpWeight n p G) * X G)
        = gnpExp n p X := by
    have hfilter : gnpExp n p X = ∑ G ∈ S, gnpWeight n p G * X G := by
      unfold gnpExp
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases hpos : 0 < X G
      · simp [hpos]
      · have hzero : X G = 0 := le_antisymm (not_lt.mp hpos) (hX G)
        simp [hzero]
    rw [hfilter]
    refine Finset.sum_congr rfl fun G _ => ?_
    have hsq := Real.mul_self_sqrt (gnpWeight_nonneg hp0 hp1 G)
    calc
      Real.sqrt (gnpWeight n p G) * (Real.sqrt (gnpWeight n p G) * X G)
          = (Real.sqrt (gnpWeight n p G) * Real.sqrt (gnpWeight n p G)) * X G := by ring
      _ = gnpWeight n p G * X G := by rw [hsq]
  have hrhs1 : ∑ G ∈ S, Real.sqrt (gnpWeight n p G) ^ 2 = gnpProb n p (fun G => 0 < X G) := by
    unfold gnpProb
    refine Finset.sum_congr rfl fun G _ => Real.sq_sqrt (gnpWeight_nonneg hp0 hp1 G)
  have hrhs2 :
      ∑ G ∈ S, (Real.sqrt (gnpWeight n p G) * X G) ^ 2 ≤ gnpExp n p (fun G => X G ^ 2) := by
    have heq :
        ∑ G ∈ S, (Real.sqrt (gnpWeight n p G) * X G) ^ 2
          = ∑ G ∈ S, gnpWeight n p G * X G ^ 2 := by
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [mul_pow, Real.sq_sqrt (gnpWeight_nonneg hp0 hp1 G)]
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg fun G =>
      mul_nonneg (gnpWeight_nonneg hp0 hp1 G) (sq_nonneg _)
  rw [hlhs, hrhs1] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_left hrhs2 (gnpProb_nonneg hp0 hp1 _))

/-- Paley–Zygmund inequality in `G(n, m)`: for `X ≥ 0` with `E[X^2] > 0`,
`E[X]^2 / E[X^2] ≤ P(X > 0)`. -/
theorem gnmExp_paley_zygmund {n m : ℕ}
    (X : SimpleGraph (Fin n) → ℝ) (hX : ∀ G, 0 ≤ X G)
    (hEX2 : 0 < gnmExp n m (fun G => X G ^ 2)) :
    (gnmExp n m X) ^ 2 / gnmExp n m (fun G => X G ^ 2)
      ≤ gnmProb n m (fun G => 0 < X G) := by
  have hden_pos : (0 : ℝ) < ((n.choose 2).choose m : ℝ) := by
    by_contra hle
    have h0 : ((n.choose 2).choose m : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    simp [gnmExp, h0] at hEX2
  rw [div_le_iff₀ hEX2]
  set S := (graphsWithEdges n m).filter (fun G => 0 < X G)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) X
  have hlhs : ∑ G ∈ S, (1 : ℝ) * X G = ∑ G ∈ graphsWithEdges n m, X G := by
    simp only [one_mul, S, Finset.sum_filter]
    refine (Finset.sum_congr rfl fun G _ => ?_).symm
    by_cases hpos : 0 < X G
    · simp [hpos]
    · have hzero : X G = 0 := le_antisymm (not_lt.mp hpos) (hX G)
      simp [hzero]
  have hrhs1 : ∑ _G ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by simp
  have hrhs2 : ∑ G ∈ S, X G ^ 2 ≤ ∑ G ∈ graphsWithEdges n m, X G ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun G _ _ => sq_nonneg _
  rw [hlhs, hrhs1] at hcs
  have hmain : (∑ G ∈ graphsWithEdges n m, X G) ^ 2
      ≤ (S.card : ℝ) * ∑ G ∈ graphsWithEdges n m, X G ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_left hrhs2 (Nat.cast_nonneg _))
  unfold gnmExp gnmProb
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hmain (sq_nonneg _)

/-! ### Part 6: Exact Cylinder Edge Probabilities in `G(n, p)` and `G(n, m)` -/

/-- Exact product probability in `G(n, p)` of requiring all edges in `A` present
and all edges in `B` absent. -/
theorem gnpProb_sub_edges {n : ℕ} (p : ℝ) (A B : Finset (Sym2 (Fin n)))
    (hA : A ⊆ edgePairs n) (hB : B ⊆ edgePairs n) (hAB : Disjoint A B) :
    gnpProb n p (fun G => A ⊆ G.edgeFinset ∧ Disjoint B G.edgeFinset)
      = p ^ A.card * (1 - p) ^ B.card := by
  rw [gnpProb_eq_exp_indicator, gnpExp_eq_powersetExp]
  unfold powersetExp
  trans (∑ T ∈ (edgePairs n).powerset.filter (fun T => A ⊆ T ∧ Disjoint B T),
      bernoulliWeight (edgePairs n) p T)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    dsimp only
    rw [edgeFinset_graphOfFinset (Finset.mem_powerset.mp hT)]
    by_cases h : A ⊆ T ∧ Disjoint B T <;> simp [h]
  · exact sum_bernoulliWeight_cylinder (edgePairs n) A B p hA hB hAB

/-- Exact hypergeometric probability in `G(n, m)` of requiring all edges in `A` present
and all edges in `B` absent (when `A.card ≤ m`). -/
theorem gnmProb_sub_edges {n m : ℕ} (A B : Finset (Sym2 (Fin n)))
    (hA : A ⊆ edgePairs n) (hB : B ⊆ edgePairs n) (hAB : Disjoint A B)
    (hAm : A.card ≤ m) :
    gnmProb n m (fun G => A ⊆ G.edgeFinset ∧ Disjoint B G.edgeFinset)
      = ((n.choose 2 - A.card - B.card).choose (m - A.card) : ℝ)
          / ((n.choose 2).choose m : ℝ) := by
  unfold gnmProb
  congr 1
  norm_cast
  let R := edgePairs n \ (A ∪ B)
  have hdisj_AR : Disjoint A R := Finset.disjoint_sdiff.mono_left Finset.subset_union_left
  have hdisj_BR : Disjoint B R := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
  have hcard_R : R.card = n.choose 2 - A.card - B.card := by
    have hAB_sub : A ∪ B ⊆ edgePairs n := Finset.union_subset hA hB
    have h1 : R.card + (A ∪ B).card = (edgePairs n).card := Finset.card_sdiff_add_card_eq_card hAB_sub
    rw [Finset.card_union_of_disjoint hAB, card_edgePairs] at h1
    omega
  rw [← hcard_R, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun G _ => G.edgeFinset \ A) ?_ ?_ ?_
  · intro G hG
    simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rcases hG with ⟨hcard, hAG, hBG⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Finset.mem_sdiff] at he
      rw [Finset.mem_sdiff]
      refine ⟨edgeFinset_subset_edgePairs G he.1, ?_⟩
      intro heAB
      rcases Finset.mem_union.mp heAB with heA | heB
      · exact he.2 heA
      · exact Finset.disjoint_left.mp hBG heB he.1
    · have hs := Finset.card_sdiff_add_card_eq_card hAG
      omega
  · intro G₁ hG₁ G₂ hG₂ heq
    simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hG₁ hG₂
    have h1 : G₁.edgeFinset = A ∪ (G₁.edgeFinset \ A) := (Finset.union_sdiff_of_subset hG₁.2.1).symm
    have h2 : G₂.edgeFinset = A ∪ (G₂.edgeFinset \ A) := (Finset.union_sdiff_of_subset hG₂.2.1).symm
    exact SimpleGraph.edgeFinset_inj.mp (by rw [h1, h2, heq])
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    rcases hU with ⟨hUR, hUcard⟩
    have hAU_sub : A ∪ U ⊆ edgePairs n := Finset.union_subset hA (hUR.trans Finset.sdiff_subset)
    have hAU_disj : Disjoint A U := hdisj_AR.mono_right hUR
    refine ⟨graphOfFinset (A ∪ U), ?_, ?_⟩
    · simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        edgeFinset_graphOfFinset hAU_sub]
      refine ⟨?_, Finset.subset_union_left, ?_⟩
      · rw [Finset.card_union_of_disjoint hAU_disj, hUcard]
        omega
      · rw [Finset.disjoint_union_right]
        exact ⟨hAB.symm, hdisj_BR.mono_right hUR⟩
    · rw [edgeFinset_graphOfFinset hAU_sub]
      exact Finset.union_sdiff_cancel_left hAU_disj

/-! ### Part 7: Harris–FKG Inequality on `SimpleGraph (Fin n)` -/

/-- **Functional Harris–FKG Inequality (Increasing Functions):**
If `f, g : SimpleGraph (Fin n) → ℝ` are both monotone (`G₁ ≤ G₂ → f G₁ ≤ f G₂`), then
`E[f] * E[g] ≤ E[f * g]` (equivalently `Cov(f, g) ≥ 0`) under `G(n, p)`. -/
theorem harris_fkg_exp_increasing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : SimpleGraph (Fin n) → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    gnpExp n p f * gnpExp n p g ≤ gnpExp n p (fun G => f G * g G) := by
  rw [gnpExp_eq_powersetExp, gnpExp_eq_powersetExp, gnpExp_eq_powersetExp]
  refine harris_fkg_powerset (edgePairs n) hp0 hp1
    (fun E => f (graphOfFinset E)) (fun E => g (graphOfFinset E)) ?_ ?_
  · intro T₁ hT₁ T₂ hT₂ hsub
    apply hf
    rw [← SimpleGraph.edgeFinset_subset_edgeFinset,
      edgeFinset_graphOfFinset (Finset.mem_powerset.mp hT₁),
      edgeFinset_graphOfFinset (Finset.mem_powerset.mp hT₂)]
    exact hsub
  · intro T₁ hT₁ T₂ hT₂ hsub
    apply hg
    rw [← SimpleGraph.edgeFinset_subset_edgeFinset,
      edgeFinset_graphOfFinset (Finset.mem_powerset.mp hT₁),
      edgeFinset_graphOfFinset (Finset.mem_powerset.mp hT₂)]
    exact hsub

/-- **Functional Harris–FKG Inequality (Decreasing Functions):**
If `f, g : SimpleGraph (Fin n) → ℝ` are both antitone (`G₁ ≤ G₂ → f G₂ ≤ f G₁`), then
`E[f] * E[g] ≤ E[f * g]` under `G(n, p)`. -/
theorem harris_fkg_exp_decreasing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : SimpleGraph (Fin n) → ℝ)
    (hf : Antitone f) (hg : Antitone g) :
    gnpExp n p f * gnpExp n p g ≤ gnpExp n p (fun G => f G * g G) := by
  have h := harris_fkg_exp_increasing hp0 hp1 (fun G => -f G) (fun G => -g G)
    (fun _ _ hle => neg_le_neg (hf hle))
    (fun _ _ hle => neg_le_neg (hg hle))
  have hnegf : gnpExp n p (fun G => -f G) = -gnpExp n p f := by
    simpa [neg_one_mul] using gnpExp_mul_const p (-1) f
  have hnegg : gnpExp n p (fun G => -g G) = -gnpExp n p g := by
    simpa [neg_one_mul] using gnpExp_mul_const p (-1) g
  have hprod : (fun G => (-f G) * (-g G)) = (fun G => f G * g G) := by
    funext G; ring
  rw [hnegf, hnegg, hprod] at h
  linarith

/-- Covariance form of Harris–FKG for two increasing functions: `0 ≤ Cov(f, g)`. -/
theorem harris_fkg_cov_increasing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : SimpleGraph (Fin n) → ℝ) (hf : Monotone f) (hg : Monotone g) :
    0 ≤ gnpCov n p f g := by
  rw [gnpCov_eq_exp_mul_sub]
  linarith [harris_fkg_exp_increasing hp0 hp1 f g hf hg]

/-- Covariance form of Harris–FKG for two decreasing functions: `0 ≤ Cov(f, g)`. -/
theorem harris_fkg_cov_decreasing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : SimpleGraph (Fin n) → ℝ) (hf : Antitone f) (hg : Antitone g) :
    0 ≤ gnpCov n p f g := by
  rw [gnpCov_eq_exp_mul_sub]
  linarith [harris_fkg_exp_decreasing hp0 hp1 f g hf hg]

/-- **Event-Level Harris–FKG Inequality (Increasing Events):**
If `A, B` are monotone graph properties, then `P(A) * P(B) ≤ P(A ∧ B)` under `G(n, p)`. -/
theorem harris_fkg_increasing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : SimpleGraph (Fin n) → Prop)
    (hA : ∀ G₁ G₂, G₁ ≤ G₂ → A G₁ → A G₂)
    (hB : ∀ G₁ G₂, G₁ ≤ G₂ → B G₁ → B G₂) :
    gnpProb n p A * gnpProb n p B ≤ gnpProb n p (fun G => A G ∧ B G) := by
  rw [gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator]
  refine le_trans (harris_fkg_exp_increasing hp0 hp1
    (fun G => if A G then (1 : ℝ) else 0) (fun G => if B G then (1 : ℝ) else 0) ?_ ?_) (le_of_eq ?_)
  · intro G₁ G₂ hle
    by_cases ha₁ : A G₁
    · simp [ha₁, hA G₁ G₂ hle ha₁]
    · by_cases ha₂ : A G₂ <;> simp [ha₁, ha₂]
  · intro G₁ G₂ hle
    by_cases hb₁ : B G₁
    · simp [hb₁, hB G₁ G₂ hle hb₁]
    · by_cases hb₂ : B G₂ <;> simp [hb₁, hb₂]
  · unfold gnpExp
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases ha : A G <;> by_cases hb : B G <;> simp [ha, hb]

/-- **Event-Level Harris–FKG Inequality (Decreasing Events):**
If `A, B` are antitone graph properties, then `P(A) * P(B) ≤ P(A ∧ B)` under `G(n, p)`. -/
theorem harris_fkg_decreasing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : SimpleGraph (Fin n) → Prop)
    (hA : ∀ G₁ G₂, G₁ ≤ G₂ → A G₂ → A G₁)
    (hB : ∀ G₁ G₂, G₁ ≤ G₂ → B G₂ → B G₁) :
    gnpProb n p A * gnpProb n p B ≤ gnpProb n p (fun G => A G ∧ B G) := by
  rw [gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator]
  refine le_trans (harris_fkg_exp_decreasing hp0 hp1
    (fun G => if A G then (1 : ℝ) else 0) (fun G => if B G then (1 : ℝ) else 0) ?_ ?_) (le_of_eq ?_)
  · intro G₁ G₂ hle
    by_cases ha₂ : A G₂
    · simp [ha₂, hA G₁ G₂ hle ha₂]
    · by_cases ha₁ : A G₁ <;> simp [ha₁, ha₂]
  · intro G₁ G₂ hle
    by_cases hb₂ : B G₂
    · simp [hb₂, hB G₁ G₂ hle hb₂]
    · by_cases hb₁ : B G₁ <;> simp [hb₁, hb₂]
  · unfold gnpExp
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases ha : A G <;> by_cases hb : B G <;> simp [ha, hb]

/-- **Event-Level Harris–FKG Negative Correlation (Decreasing vs. Increasing):**
If `A` is decreasing and `B` is increasing, then `P(A ∧ B) ≤ P(A) * P(B)` under `G(n, p)`. -/
theorem harris_fkg_decreasing_increasing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : SimpleGraph (Fin n) → Prop)
    (hA : ∀ G₁ G₂, G₁ ≤ G₂ → A G₂ → A G₁)
    (hB : ∀ G₁ G₂, G₁ ≤ G₂ → B G₁ → B G₂) :
    gnpProb n p (fun G => A G ∧ B G) ≤ gnpProb n p A * gnpProb n p B := by
  have hdec := harris_fkg_decreasing hp0 hp1 A (fun G => ¬ B G) hA
    (fun G₁ G₂ hle hnot hb₁ => hnot (hB G₁ G₂ hle hb₁))
  have hsplit : gnpProb n p (fun G => A G ∧ B G) + gnpProb n p (fun G => A G ∧ ¬ B G)
      = gnpProb n p A := by
    unfold gnpProb
    rw [← Finset.sum_union]
    · congr 1
      ext G
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro G h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 h1.2
  rw [gnpProb_compl] at hdec
  linarith

end ChiGnpE2E
