module

public import TSP.Wave17PlanarFourPortGluing

/-!
# Wave 20: Series-Parallel Medial Closing Law (`G_p` & Phase Lemma) and Single-Point `4/3` `2-ECSS`

This module formalizes two Wave 18 breakthroughs directly on top of `TSP.Wave17PlanarFourPortGluing`:

1. **Wave 18D Series-Parallel Medial Closing Law (`TSP.Wave20` §1–§4):**
   - The uniform 9-state rails/ends frame `UniformState` and exact bijections (`Equiv`) with
     `TSP.Wave17.BoundaryState` in both series and parallel root frames, proving exact port-mono
     correspondence `portMono = 1 - TSP.Wave17.portMarginal`.
   - The 4-dimensional 5-vertex simplex polytope `InGp` and the closing law `nuClosing`, including
     the exact `↔` 5-vertex characterization (`inGp_iff_convexHull_fiveVertices`) and the key
     inequalities `Deq ≥ RJ`, `Dx ≥ RJ`.
   - Both explicit Phase Lemma constructions for arbitrary chain length `k ≥ 2` and arbitrary
     connector weights `w : Fin (k - 1) → ℚ` (`w ≥ 0`, `∑ w = μ .RJ`):
     * **Recipe A** (`recipeA_valid`): single-change mixture (`InGp` with `k` even, `nuClosing` with `k` odd).
     * **Recipe B** (`recipeB_valid`): blip mixture (`InGp` with `k` odd, `nuClosing` with `k` even).
   - **Unified Chain Closure Theorem (`sp_closing_law_chain_closure`):** for every `k ≥ 2`,
     every `μ ∈ G_p ∪ {ν}`, and every connector weight vector `w`, the explicit finite outcome law
     matches parent marginal `μ`, delivers `InGp (childLaw i)` at every child `i : Fin k`,
     achieves interior angle mono probabilities `1/3 + w j ≥ 1/3` (edge loads `≤ 2/3`), and
     satisfies both-axes Marked Parity (`Pr[rails differ] = Pr[ends differ] = 2/3`) at every child!

2. **Wave 18A Theorem 2: 6-Line Single-Point Zero-Doubling `4/3` `2-ECSS` (`TSP.Wave20` §5–§6):**
   - The 15-state planar 4-port `2-ECSS` operad `TwoECSSState` with the exact 67-pair horizontal
     (`transH`) and vertical (`transV`) transition tables, verified via `decide +kernel` for exact
     count (`67`), port consistency, and `D₂` / diagonal-involution `σ` equivariance.
   - The single `D₄`-invariant 6-state point
     `μ* = (1/6)(s13 + s24 + t123 + t124 + t134 + t234)`:
     exact fixed point of BOTH `∘_H` and `∘_V` (`muStar_fixed_point_H`, `muStar_fixed_point_V`)
     via deterministic 6-to-6 bijections with every port and middle gluing-edge load identically
     `2/3`, yielding `sp2ECSS_muStar_realizable` for EVERY Series-Parallel medial expression tree!
-/

@[expose] public section

open Finset

namespace TSP.Wave20

/-! ## 1. Uniform Rails/Ends Frame and Exact Bijections with `TSP.Wave17.BoundaryState` -/

/-- The 9 planar 4-port boundary states in Wave 18D's rotation-free rails/ends uniform frame. -/
inductive UniformState : Type
  | Eq1 | Eq2 | Deq | Dx | h1 | h2 | J | RJ | EJ
  deriving DecidableEq, Repr

instance : Fintype UniformState where
  elems := {.Eq1, .Eq2, .Deq, .Dx, .h1, .h2, .J, .RJ, .EJ}
  complete := fun x => by cases x <;> decide

theorem sum_uniformState (f : UniformState → ℚ) :
    ∑ s : UniformState, f s =
      f .Eq1 + f .Eq2 + f .Deq + f .Dx + f .h1 + f .h2 + f .J + f .RJ + f .EJ := by
  change ∑ s ∈ ({.Eq1, .Eq2, .Deq, .Dx, .h1, .h2, .J, .RJ, .EJ} : Finset UniformState), f s = _
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true]
  ring

/-- Bijection from the uniform frame to `TSP.Wave17.BoundaryState` for a series-rooted block
(rails = faces `(a, b)`, ends = terminals `(s, t)`, `RJ ↦ P1 = P_LR`, `EJ ↦ P2 = P_TB`). -/
def toSeriesFrame : UniformState ≃ TSP.Wave17.BoundaryState where
  toFun
    | .Eq1 => .s34
    | .Eq2 => .s12
    | .Deq => .s24
    | .Dx  => .s13
    | .h1  => .s23
    | .h2  => .s14
    | .J   => .J
    | .RJ  => .P1
    | .EJ  => .P2
  invFun
    | .s34 => .Eq1
    | .s12 => .Eq2
    | .s24 => .Deq
    | .s13 => .Dx
    | .s23 => .h1
    | .s14 => .h2
    | .J   => .J
    | .P1  => .RJ
    | .P2  => .EJ
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun s => by cases s <;> rfl

/-- Bijection from the uniform frame to `TSP.Wave17.BoundaryState` for a parallel-rooted block
(rails = terminals `(s, t)`, ends = faces `(a, b)`, `RJ ↦ P2 = P_TB`, `EJ ↦ P1 = P_LR`). -/
def toParallelFrame : UniformState ≃ TSP.Wave17.BoundaryState where
  toFun
    | .Eq1 => .s23
    | .Eq2 => .s14
    | .Deq => .s24
    | .Dx  => .s13
    | .h1  => .s34
    | .h2  => .s12
    | .J   => .J
    | .RJ  => .P2
    | .EJ  => .P1
  invFun
    | .s23 => .Eq1
    | .s14 => .Eq2
    | .s24 => .Deq
    | .s13 => .Dx
    | .s34 => .h1
    | .s12 => .h2
    | .J   => .J
    | .P2  => .RJ
    | .P1  => .EJ
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun s => by cases s <;> rfl

/-- The four port monochromatic probabilities in the uniform frame (`load = 1 - mono`). -/
def portMonoE1R1 (μ : UniformState → ℚ) : ℚ := μ .Eq1 + μ .Deq + μ .h1
def portMonoE1R2 (μ : UniformState → ℚ) : ℚ := μ .Eq2 + μ .Dx  + μ .h1
def portMonoE2R1 (μ : UniformState → ℚ) : ℚ := μ .Eq1 + μ .Dx  + μ .h2
def portMonoE2R2 (μ : UniformState → ℚ) : ℚ := μ .Eq2 + μ .Deq + μ .h2

/-- Exact correspondence between uniform port monos and `1 - TSP.Wave17.portMarginal` in the
series-rooted frame. -/
theorem seriesFrame_portMonos (μ : UniformState → ℚ) (hsum : ∑ s, μ s = 1) :
    let μS := fun b => μ (toSeriesFrame.symm b)
    1 - TSP.Wave17.portMarginal μS 0 = portMonoE1R1 μ ∧
    1 - TSP.Wave17.portMarginal μS 1 = portMonoE2R1 μ ∧
    1 - TSP.Wave17.portMarginal μS 2 = portMonoE2R2 μ ∧
    1 - TSP.Wave17.portMarginal μS 3 = portMonoE1R2 μ := by
  dsimp only
  rw [TSP.Wave17.portMarginal_zero, TSP.Wave17.portMarginal_one,
      TSP.Wave17.portMarginal_two, TSP.Wave17.portMarginal_three]
  rw [sum_uniformState] at hsum
  simp only [TSP.Wave17.S4, toSeriesFrame, Equiv.coe_fn_symm_mk,
    portMonoE1R1, portMonoE1R2, portMonoE2R1, portMonoE2R2]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact correspondence between uniform port monos and `1 - TSP.Wave17.portMarginal` in the
parallel-rooted frame. -/
theorem parallelFrame_portMonos (μ : UniformState → ℚ) (hsum : ∑ s, μ s = 1) :
    let μP := fun b => μ (toParallelFrame.symm b)
    1 - TSP.Wave17.portMarginal μP 0 = portMonoE1R1 μ ∧
    1 - TSP.Wave17.portMarginal μP 1 = portMonoE1R2 μ ∧
    1 - TSP.Wave17.portMarginal μP 2 = portMonoE2R2 μ ∧
    1 - TSP.Wave17.portMarginal μP 3 = portMonoE2R1 μ := by
  dsimp only
  rw [TSP.Wave17.portMarginal_zero, TSP.Wave17.portMarginal_one,
      TSP.Wave17.portMarginal_two, TSP.Wave17.portMarginal_three]
  rw [sum_uniformState] at hsum
  simp only [TSP.Wave17.S4, toParallelFrame, Equiv.coe_fn_symm_mk,
    portMonoE1R1, portMonoE1R2, portMonoE2R1, portMonoE2R2]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## 2. The 5-Vertex Simplex Polytope `G_p` and the Closing Law `ν` -/

/-- Wave 18D's inductive invariant polytope `G_p` in the uniform frame:
`J = EJ = 0`, `Eq1 + Eq2 = h1 + h2`, `Eq1 + Eq2 + Deq + Dx = 2/3`, and all four port monos `≥ 1/3`. -/
def InGp (μ : UniformState → ℚ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧
  ∑ s, μ s = 1 ∧
  μ .J = 0 ∧
  μ .EJ = 0 ∧
  μ .Eq1 + μ .Eq2 = μ .h1 + μ .h2 ∧
  μ .Eq1 + μ .Eq2 + μ .Deq + μ .Dx = 2 / 3 ∧
  1 / 3 ≤ portMonoE1R1 μ ∧
  1 / 3 ≤ portMonoE1R2 μ ∧
  1 / 3 ≤ portMonoE2R1 μ ∧
  1 / 3 ≤ portMonoE2R2 μ

/-- The Closing Law `ν = (Eq1 + Eq2 + RJ) / 3`, mapping to `ν_S2` in the series frame and `ν_P2`
in the parallel frame. -/
def nuClosing : UniformState → ℚ
  | .Eq1 => 1 / 3
  | .Eq2 => 1 / 3
  | .RJ  => 1 / 3
  | _    => 0

lemma nuClosing_sum : ∑ s : UniformState, nuClosing s = 1 := by
  rw [sum_uniformState]; norm_num [nuClosing]

lemma nuClosing_nonneg (s : UniformState) : 0 ≤ nuClosing s := by
  cases s <;> norm_num [nuClosing]

lemma nuClosing_portMonos :
    portMonoE1R1 nuClosing = 1 / 3 ∧ portMonoE1R2 nuClosing = 1 / 3 ∧
    portMonoE2R1 nuClosing = 1 / 3 ∧ portMonoE2R2 nuClosing = 1 / 3 := by
  norm_num [portMonoE1R1, portMonoE1R2, portMonoE2R1, portMonoE2R2, nuClosing]

/-- Key `G_p` identities: `RJ = 1/3 - (h1 + h2)`, `Deq ≥ RJ`, `Dx ≥ RJ`, and `Pr[ends differ] = 2/3`. -/
lemma InGp.identities {μ : UniformState → ℚ} (h : InGp μ) :
    μ .RJ = 1 / 3 - (μ .h1 + μ .h2) ∧
    μ .RJ ≤ μ .Deq ∧
    μ .RJ ≤ μ .Dx ∧
    μ .Deq + μ .Dx + μ .h1 + μ .h2 = 2 / 3 := by
  obtain ⟨_, hsum, hJ, hEJ, hEqh, hRD, hp1, hp2, hp3, hp4⟩ := h
  rw [sum_uniformState] at hsum
  unfold portMonoE1R1 at hp1; unfold portMonoE1R2 at hp2
  unfold portMonoE2R1 at hp3; unfold portMonoE2R2 at hp4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The 5 extreme vertices of the 4-dimensional polytope `G_p`:
`v0 = (Deq + Dx + RJ)/3` and the four uniform 3-state laws `U₀, U₁, U₂, U₃`. -/
def gpVertex (i : Fin 5) (s : UniformState) : ℚ :=
  match i.val, s with
  | 0, .Deq => 1 / 3 | 0, .Dx  => 1 / 3 | 0, .RJ => 1 / 3
  | 1, .Eq1 => 1 / 3 | 1, .Deq => 1 / 3 | 1, .h1 => 1 / 3
  | 2, .Eq2 => 1 / 3 | 2, .Dx  => 1 / 3 | 2, .h1 => 1 / 3
  | 3, .Eq1 => 1 / 3 | 3, .Dx  => 1 / 3 | 3, .h2 => 1 / 3
  | 4, .Eq2 => 1 / 3 | 4, .Deq => 1 / 3 | 4, .h2 => 1 / 3
  | _, _ => 0

lemma gpVertex_inGp (i : Fin 5) : InGp (gpVertex i) := by
  fin_cases i
  all_goals
    refine ⟨fun s => by cases s <;> norm_num [gpVertex], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rw [sum_uniformState]
    all_goals norm_num [gpVertex, portMonoE1R1, portMonoE1R2, portMonoE2R1, portMonoE2R2]

/-- **Exact 5-Vertex Simplex Theorem for `G_p` (`↔`):**
A law `μ` belongs to `G_p` if and only if it is a convex combination of the 5 explicit vertices
`gpVertex 0 .. gpVertex 4`. -/
theorem inGp_iff_convexHull_fiveVertices (μ : UniformState → ℚ) :
    InGp μ ↔
      ∃ w : Fin 5 → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i : Fin 5, w i = 1 ∧
        ∀ s : UniformState, μ s = ∑ i : Fin 5, w i * gpVertex i s := by
  constructor
  · intro h
    obtain ⟨hnn, hsum, hJ, hEJ, hEqh, hRD, hp1, hp2, hp3, hp4⟩ := h
    rw [sum_uniformState] at hsum
    unfold portMonoE1R1 at hp1; unfold portMonoE1R2 at hp2
    unfold portMonoE2R1 at hp3; unfold portMonoE2R2 at hp4
    let w : Fin 5 → ℚ := fun i =>
      match i.val with
      | 0 => 3 * μ .RJ
      | 1 => (3 / 2 : ℚ) * (μ .Eq1 + μ .Deq + μ .h1 - 1 / 3)
      | 2 => (3 / 2 : ℚ) * (μ .Eq2 + μ .Dx  + μ .h1 - 1 / 3)
      | 3 => (3 / 2 : ℚ) * (μ .Eq1 + μ .Dx  + μ .h2 - 1 / 3)
      | _ => (3 / 2 : ℚ) * (μ .Eq2 + μ .Deq + μ .h2 - 1 / 3)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp only [w]; linarith [hnn .RJ]
      · simp only [w]; linarith
      · simp only [w]; linarith
      · simp only [w]; norm_num; linarith
      · simp only [w]; norm_num; linarith
    · rw [Fin.sum_univ_five]; simp only [w]; norm_num; linarith
    · intro s
      rw [Fin.sum_univ_five]
      cases s <;> simp only [w, gpVertex] <;> norm_num <;> linarith
  · rintro ⟨w, hwnn, hwsum, hμ⟩
    rw [Fin.sum_univ_five] at hwsum
    have hval : ∀ s, μ s =
        w 0 * gpVertex 0 s + w 1 * gpVertex 1 s + w 2 * gpVertex 2 s +
        w 3 * gpVertex 3 s + w 4 * gpVertex 4 s := fun s => by
      rw [hμ s, Fin.sum_univ_five]
    have hw0 := hwnn 0; have hw1 := hwnn 1; have hw2 := hwnn 2; have hw3 := hwnn 3; have hw4 := hwnn 4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s; rw [hval s]; cases s <;> norm_num [gpVertex] <;> linarith
    · rw [sum_uniformState]; simp only [hval]; norm_num [gpVertex]; linarith
    · rw [hval .J]; norm_num [gpVertex]
    · rw [hval .EJ]; norm_num [gpVertex]
    · simp only [hval]; norm_num [gpVertex]; linarith
    · simp only [hval]; norm_num [gpVertex]; linarith
    · unfold portMonoE1R1; simp only [hval]; norm_num [gpVertex]; linarith
    · unfold portMonoE1R2; simp only [hval]; norm_num [gpVertex]; linarith
    · unfold portMonoE2R1; simp only [hval]; norm_num [gpVertex]; linarith
    · unfold portMonoE2R2; simp only [hval]; norm_num [gpVertex]; linarith

/-! ## 3. The Phase Lemma: Recipes A & B for Arbitrary `k ≥ 2` -/

/-- A weighted list of phase sequences `s : Fin (k + 1) → Bool`. -/
abbrev PhaseDist (k : ℕ) := List (ℚ × (Fin (k + 1) → Bool))

/-- Total mass of phase sequences with prescribed endpoints `(s₀, s_k) = (a, b)`. -/
def phaseEndpointMass {k : ℕ} (L : PhaseDist k) (a b : Bool) : ℚ :=
  ((L.filter fun x => decide (x.2 0 = a ∧ x.2 (Fin.last k) = b)).map Prod.fst).sum

/-- Total mass of phase sequences that change phase at step `i : Fin k` (`s_i ≠ s_{i+1}`). -/
def phaseChangeMass {k : ℕ} (L : PhaseDist k) (i : Fin k) : ℚ :=
  ((L.filter fun x => decide (x.2 i.castSucc ≠ x.2 i.succ)).map Prod.fst).sum

/-- Total mass of phase sequences having `s_j = true` at position `j : Fin (k + 1)`. -/
def phaseOneMass {k : ℕ} (L : PhaseDist k) (j : Fin (k + 1)) : ℚ :=
  ((L.filter fun x => x.2 j).map Prod.fst).sum

/-- Total mass of a phase distribution. -/
def phaseTotalMass {k : ℕ} (L : PhaseDist k) : ℚ :=
  (L.map Prod.fst).sum

/-- Helper: filtered sum of a `List.ofFn` equals a `Finset.sum` over `Fin n`. -/
private lemma list_filter_map_fst_ofFn {α : Type*} {n : ℕ} (f : Fin n → ℚ × α) (p : ℚ × α → Bool) :
    (((List.ofFn f).filter p).map Prod.fst).sum =
      ∑ i : Fin n, if p (f i) then (f i).1 else 0 := by
  have h1 : ∀ (l : List (ℚ × α)),
      ((l.filter p).map Prod.fst).sum = (l.map fun x => if p x then x.1 else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases h : p hd <;> simp [ih]
  rw [h1, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma list_filter_map_fst_append {α : Type*} (L₁ L₂ : List (ℚ × α)) (p : ℚ × α → Bool) :
    (((L₁ ++ L₂).filter p).map Prod.fst).sum =
      ((L₁.filter p).map Prod.fst).sum + ((L₂.filter p).map Prod.fst).sum := by
  rw [List.filter_append, List.map_append, List.sum_append]

private lemma list_filter_map_fst_cons {α : Type*} (x : ℚ × α) (L : List (ℚ × α)) (p : ℚ × α → Bool) :
    (((x :: L).filter p).map Prod.fst).sum =
      (if p x then x.1 else 0) + ((L.filter p).map Prod.fst).sum := by
  simp only [List.filter_cons]
  cases h : p x <;> simp

/-- Connector/end weight array `P : Fin (k + 1) → ℚ` with `P 0 = h1`, `P k = h2`,
and `P (j + 1) = w j` for interior `j : Fin (k - 1)`. -/
def chainP {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ) (j : Fin (k + 1)) : ℚ :=
  if j.val = 0 then h1
  else if hlt : j.val < k then w ⟨j.val - 1, by omega⟩
  else h2

lemma chainP_nonneg {k : ℕ} (hk : 2 ≤ k) {h1 h2 : ℚ} {w : Fin (k - 1) → ℚ}
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hw : ∀ j, 0 ≤ w j) (j : Fin (k + 1)) :
    0 ≤ chainP hk h1 h2 w j := by
  unfold chainP
  split_ifs
  · exact hh1
  · exact hw _
  · exact hh2

lemma chainP_sum {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ) :
    ∑ j : Fin (k + 1), chainP hk h1 h2 w j = h1 + h2 + ∑ j : Fin (k - 1), w j := by
  rw [Fin.sum_univ_succ]
  have h0 : chainP hk h1 h2 w 0 = h1 := by simp [chainP]
  have hcast : ∀ (m : ℕ) (hm : m + 1 = k),
      (∑ x : Fin k, chainP hk h1 h2 w x.succ) =
        (∑ j : Fin (k - 1), w j) + h2 := by
    intro m hm
    subst hm
    rw [Fin.sum_univ_castSucc]
    have hlast : chainP hk h1 h2 w (Fin.last m).succ = h2 := by
      simp [chainP, Fin.last]
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [chainP, x.isLt]
  rw [h0, hcast (k - 1) (by omega)]
  ring

/-- Step phase-change demand `q i = P i + P (i + 1)` for child `i : Fin k`. -/
def chainQ {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ) (i : Fin k) : ℚ :=
  chainP hk h1 h2 w i.castSucc + chainP hk h1 h2 w i.succ

lemma chainQ_sum {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ) :
    ∑ i : Fin k, chainQ hk h1 h2 w i = h1 + h2 + 2 * ∑ j : Fin (k - 1), w j := by
  unfold chainQ
  rw [Finset.sum_add_distrib]
  have hL : ∑ i : Fin k, chainP hk h1 h2 w i.castSucc =
      (∑ j : Fin (k + 1), chainP hk h1 h2 w j) - chainP hk h1 h2 w (Fin.last k) := by
    rw [Fin.sum_univ_castSucc]; ring
  have hR : ∑ i : Fin k, chainP hk h1 h2 w i.succ =
      (∑ j : Fin (k + 1), chainP hk h1 h2 w j) - chainP hk h1 h2 w 0 := by
    rw [Fin.sum_univ_succ]; ring
  have h0 : chainP hk h1 h2 w 0 = h1 := by simp [chainP]
  have hk_last : chainP hk h1 h2 w (Fin.last k) = h2 := by simp [chainP, show k ≠ 0 by omega]
  rw [hL, hR, h0, hk_last, chainP_sum hk h1 h2 w]
  ring

/-- **Recipe A (Single-Change Phase Law):**
Used when `m10 + m01 = ∑ i, q i` (`InGp` with `k` even, or `nuClosing` with `k` odd). -/
def recipeA {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ)
    (m11 m00 m10 m01 : ℚ) : PhaseDist k :=
  let S0 := m11 + m10
  let Sk := m11 + m01
  let δ : Fin k → ℚ := fun n =>
    (if n.val = 0 then 1 / 3 - S0 else 0) + (if n.val + 1 = k then Sk - 1 / 3 else 0)
  let seq10 : Fin k → ℚ × (Fin (k + 1) → Bool) := fun n =>
    ((chainQ hk h1 h2 w n - δ n) / 2, fun i => decide (i.val ≤ n.val))
  let seq01 : Fin k → ℚ × (Fin (k + 1) → Bool) := fun n =>
    ((chainQ hk h1 h2 w n + δ n) / 2, fun i => decide (n.val < i.val))
  [(m11, fun _ => true), (m00, fun _ => false)] ++ List.ofFn seq10 ++ List.ofFn seq01

/-- Complete soundness of **Recipe A** for ALL `k ≥ 2` and ALL connector weights `w`. -/
theorem recipeA_valid {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ)
    (m11 m00 m10 m01 : ℚ)
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hw : ∀ j, 0 ≤ w j)
    (hm11 : 0 ≤ m11) (hm00 : 0 ≤ m00)
    (hport0_lo : 1 / 3 - h1 ≤ m11 + m10) (hport0_hi : m11 + m10 ≤ 1 / 3 + h1)
    (hportk_lo : 1 / 3 - h2 ≤ m11 + m01) (hportk_hi : m11 + m01 ≤ 1 / 3 + h2)
    (hMne : m10 + m01 = ∑ i : Fin k, chainQ hk h1 h2 w i) :
    let L := recipeA hk h1 h2 w m11 m00 m10 m01
    (∀ x ∈ L, 0 ≤ x.1) ∧
    phaseEndpointMass L true true = m11 ∧
    phaseEndpointMass L false false = m00 ∧
    phaseEndpointMass L true false = m10 ∧
    phaseEndpointMass L false true = m01 ∧
    (∀ i : Fin k, phaseChangeMass L i = chainQ hk h1 h2 w i) ∧
    (∀ j : Fin (k + 1), 0 < j.val → j.val < k → phaseOneMass L j = 1 / 3) := by
  set S0 := m11 + m10
  set Sk := m11 + m01
  let δ : Fin k → ℚ := fun n =>
    (if n.val = 0 then 1 / 3 - S0 else 0) + (if n.val + 1 = k then Sk - 1 / 3 else 0)
  have hδ_sum : ∑ n : Fin k, δ n = Sk - S0 := by
    dsimp only [δ]
    rw [Finset.sum_add_distrib]
    have h0 : (∑ n : Fin k, if n.val = 0 then 1 / 3 - S0 else 0) = 1 / 3 - S0 := by
      have hfilt : (univ.filter fun n : Fin k => n.val = 0) = {⟨0, by omega⟩} := by
        ext n; simp [Fin.ext_iff]
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
    have hk' : (∑ n : Fin k, if n.val + 1 = k then Sk - 1 / 3 else 0) = Sk - 1 / 3 := by
      have hfilt : (univ.filter fun n : Fin k => n.val + 1 = k) = {⟨k - 1, by omega⟩} := by
        ext n; simp [Fin.ext_iff]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
    rw [h0, hk']; ring
  have hδ_bound : ∀ n : Fin k, -chainQ hk h1 h2 w n ≤ δ n ∧ δ n ≤ chainQ hk h1 h2 w n := by
    intro n
    have hq_nn : 0 ≤ chainQ hk h1 h2 w n :=
      add_nonneg (chainP_nonneg hk hh1 hh2 hw _) (chainP_nonneg hk hh1 hh2 hw _)
    by_cases hn0 : n.val = 0
    · have hnk : ¬ (0 + 1 = k) := by omega
      have hq_ge : h1 ≤ chainQ hk h1 h2 w n := by
        unfold chainQ
        have hP0 : chainP hk h1 h2 w n.castSucc = h1 := by simp [chainP, hn0]
        have hP1 : 0 ≤ chainP hk h1 h2 w n.succ := chainP_nonneg hk hh1 hh2 hw _
        linarith
      simp only [δ, hn0, hnk, ↓reduceIte, add_zero]
      dsimp only [S0]
      constructor <;> linarith
    · by_cases hnk : n.val + 1 = k
      · have hq_ge : h2 ≤ chainQ hk h1 h2 w n := by
          unfold chainQ
          have hP1 : chainP hk h1 h2 w n.succ = h2 := by
            simp [chainP, show ¬ (n.val + 1 < k) by omega]
          have hP0 : 0 ≤ chainP hk h1 h2 w n.castSucc := chainP_nonneg hk hh1 hh2 hw _
          linarith
        simp only [δ, hn0, hnk, ↓reduceIte, zero_add]
        dsimp only [Sk]
        constructor <;> linarith
      · simp only [δ, hn0, hnk, ↓reduceIte, add_zero]
        constructor <;> linarith
  have hsum_a : ∑ n : Fin k, (chainQ hk h1 h2 w n - δ n) / 2 = m10 := by
    have h1 : ∑ n : Fin k, (chainQ hk h1 h2 w n - δ n) / 2 =
        ((∑ n : Fin k, chainQ hk h1 h2 w n) - ∑ n : Fin k, δ n) / 2 := by
      simp_rw [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [h1, hδ_sum, ← hMne]
    dsimp only [S0, Sk]; ring
  have hsum_b : ∑ n : Fin k, (chainQ hk h1 h2 w n + δ n) / 2 = m01 := by
    have h1 : ∑ n : Fin k, (chainQ hk h1 h2 w n + δ n) / 2 =
        ((∑ n : Fin k, chainQ hk h1 h2 w n) + ∑ n : Fin k, δ n) / 2 := by
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [h1, hδ_sum, ← hMne]
    dsimp only [S0, Sk]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonnegativity
    intro x hx
    simp only [recipeA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hx
    rcases hx with ((rfl | rfl) | ⟨n, rfl⟩) | ⟨n, rfl⟩
    · exact hm11
    · exact hm00
    · have := (hδ_bound n).2; linarith
    · have := (hδ_bound n).1; linarith
  · -- Endpoint (true, true) = m11
    simp only [phaseEndpointMass, recipeA, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil,
      Fin.val_zero, Fin.val_last]
    have h10 : ∀ n : Fin k, ¬ (k ≤ n.val) := fun n => by omega
    simp [h10]
  · -- Endpoint (false, false) = m00
    simp only [phaseEndpointMass, recipeA, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil,
      Fin.val_zero, Fin.val_last]
    have h01 : ∀ n : Fin k, n.val < k := fun n => n.isLt
    simp [h01]
  · -- Endpoint (true, false) = m10
    simp only [phaseEndpointMass, recipeA, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil,
      Fin.val_zero, Fin.val_last]
    have h10 : ∀ n : Fin k, ¬ (k ≤ n.val) := fun n => by omega
    simpa [h10, δ, S0, Sk] using hsum_a
  · -- Endpoint (false, true) = m01
    simp only [phaseEndpointMass, recipeA, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil,
      Fin.val_zero, Fin.val_last]
    have h01 : ∀ n : Fin k, n.val < k := fun n => n.isLt
    simpa [h01, δ, S0, Sk] using hsum_b
  · -- Step change mass at every `i : Fin k` equals `chainQ i`
    intro i
    simp only [phaseChangeMass, recipeA, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil]
    have h10_iff : ∀ n : Fin k, (decide (i.castSucc.val ≤ n.val) ≠ decide (i.succ.val ≤ n.val)) ↔ n = i := by
      intro n
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide, Fin.ext_iff]
      omega
    have h01_iff : ∀ n : Fin k, (decide (n.val < i.castSucc.val) ≠ decide (n.val < i.succ.val)) ↔ n = i := by
      intro n
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide, Fin.ext_iff]
      omega
    simp only [decide_eq_true_eq, h10_iff, h01_iff, ne_eq, not_true_eq_false, ↓reduceIte,
      add_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ]
    ring
  · -- Interior marginal `phaseOneMass L j = 1 / 3` for `0 < j.val < k`
    intro j hj0 hjk
    simp only [phaseOneMass, recipeA, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, decide_eq_true_eq]
    -- `∑_{n ≥ j} a_n + ∑_{n < j} b_n`
    -- Since `a_n = (q_n - δ_n)/2` and `b_n = (q_n + δ_n)/2`,
    -- wait: `m11 + ∑_{n ≥ j} a_n + ∑_{n < j} b_n`!
    -- Notice `∑_{n ≥ j} a_n = m10 - ∑_{n < j} a_n`, so
    -- `m11 + (m10 - ∑_{n < j} a_n) + ∑_{n < j} b_n = (m11 + m10) + ∑_{n < j} (b_n - a_n) = S0 + ∑_{n < j} δ_n = S0 + δ_0 = 1/3`!!
    have hsplit_a :
        (∑ n : Fin k, if j.val ≤ n.val then (chainQ hk h1 h2 w n - δ n) / 2 else 0) +
        (∑ n : Fin k, if n.val < j.val then (chainQ hk h1 h2 w n - δ n) / 2 else 0) = m10 := by
      rw [← Finset.sum_add_distrib, ← hsum_a]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : j.val ≤ n.val
      · have h2 : ¬ (n.val < j.val) := by omega
        simp [h, h2]
      · have h2 : n.val < j.val := by omega
        simp [h, h2]
    have hdiff :
        (∑ n : Fin k, if n.val < j.val then (chainQ hk h1 h2 w n + δ n) / 2 else 0) -
        (∑ n : Fin k, if n.val < j.val then (chainQ hk h1 h2 w n - δ n) / 2 else 0) =
        ∑ n : Fin k, if n.val < j.val then δ n else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    have hδ_pref : (∑ n : Fin k, if n.val < j.val then δ n else 0) = 1 / 3 - S0 := by
      have hterm : ∀ n : Fin k, (if n.val < j.val then δ n else 0) =
          if n.val = 0 then 1 / 3 - S0 else 0 := by
        intro n
        by_cases hn0 : n.val = 0
        · have hnk : ¬ (0 + 1 = k) := by omega
          simp only [δ, hn0, hj0, hnk, ↓reduceIte, add_zero]
        · by_cases hlt : n.val < j.val
          · have hnk : ¬ (n.val + 1 = k) := by omega
            simp only [δ, hn0, hlt, hnk, ↓reduceIte, add_zero]
          · simp only [hn0, hlt, ↓reduceIte]
      simp_rw [hterm]
      have hfilt : (univ.filter fun n : Fin k => n.val = 0) = {⟨0, by omega⟩} := by
        ext n; simp [Fin.ext_iff]
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
    dsimp only [S0] at hδ_pref
    linarith

/-- **Recipe B (Blips Phase Law):**
Used when `m10 + m01 = h1 + h2` (`InGp` with `k` odd, or `nuClosing` with `k` even). -/
def recipeB {k : ℕ} (_hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ)
    (m11 m00 m10 m01 : ℚ) : PhaseDist k :=
  let S0 := m11 + m10
  let Sk := m11 + m01
  let rho := ∑ j : Fin (k - 1), w j
  let u1 := (h1 + S0 - 1 / 3) / 2
  let u2 := (h2 + 1 / 3 - Sk) / 2
  let blip1 : Fin (k - 1) → ℚ × (Fin (k + 1) → Bool) := fun j =>
    (w j / 2, fun i => decide (i.val ≠ j.val + 1))
  let blip0 : Fin (k - 1) → ℚ × (Fin (k + 1) → Bool) := fun j =>
    (w j / 2, fun i => decide (i.val = j.val + 1))
  [(u1, fun i => decide (i.val = 0)),
   (h1 - u1, fun i => decide (i.val ≠ 0)),
   (u2, fun i => decide (i.val < k)),
   (h2 - u2, fun i => decide (i.val = k)),
   (m11 - rho / 2, fun _ => true),
   (m00 - rho / 2, fun _ => false)] ++ List.ofFn blip1 ++ List.ofFn blip0

/-- Complete soundness of **Recipe B** for ALL `k ≥ 2` and ALL connector weights `w`. -/
theorem recipeB_valid {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ)
    (m11 m00 m10 m01 : ℚ)
    (hw : ∀ j, 0 ≤ w j)
    (hport0_lo : 1 / 3 - h1 ≤ m11 + m10) (hport0_hi : m11 + m10 ≤ 1 / 3 + h1)
    (hportk_lo : 1 / 3 - h2 ≤ m11 + m01) (hportk_hi : m11 + m01 ≤ 1 / 3 + h2)
    (hMne : m10 + m01 = h1 + h2)
    (hm11 : (∑ j : Fin (k - 1), w j) / 2 ≤ m11)
    (hm00 : (∑ j : Fin (k - 1), w j) / 2 ≤ m00) :
    let L := recipeB hk h1 h2 w m11 m00 m10 m01
    (∀ x ∈ L, 0 ≤ x.1) ∧
    phaseEndpointMass L true true = m11 ∧
    phaseEndpointMass L false false = m00 ∧
    phaseEndpointMass L true false = m10 ∧
    phaseEndpointMass L false true = m01 ∧
    (∀ i : Fin k, phaseChangeMass L i = chainQ hk h1 h2 w i) ∧
    (∀ j : Fin (k + 1), 0 < j.val → j.val < k → phaseOneMass L j = 1 / 3) := by
  set S0 := m11 + m10
  set Sk := m11 + m01
  set rho := ∑ j : Fin (k - 1), w j
  set u1 := (h1 + S0 - 1 / 3) / 2
  set u2 := (h2 + 1 / 3 - Sk) / 2
  have hu1_lo : 0 ≤ u1 := by dsimp only [u1, S0]; linarith
  have hu1_hi : u1 ≤ h1 := by dsimp only [u1, S0]; linarith
  have hu2_lo : 0 ≤ u2 := by dsimp only [u2, Sk]; linarith
  have hu2_hi : u2 ≤ h2 := by dsimp only [u2, Sk]; linarith
  have hsum_half : ∑ j : Fin (k - 1), w j / 2 = rho / 2 := by
    rw [← Finset.sum_div]
  have h0k : (0 : ℕ) ≠ k := by omega
  have hk0 : k ≠ 0 := by omega
  have h0ltk : 0 < k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonnegativity
    intro x hx
    simp only [recipeB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hx
    rcases hx with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact hu1_lo
    · linarith
    · exact hu2_lo
    · linarith
    · linarith
    · linarith
    · linarith [hw j]
    · linarith [hw j]
  · -- Endpoint (true, true) = m11
    simp only [phaseEndpointMass, recipeB, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil,
      Fin.val_zero, Fin.val_last]
    have hb1 : ∀ j : Fin (k - 1), (0 ≠ j.val + 1) ∧ (k ≠ j.val + 1) := fun j => by omega
    simp [h0k, hk0, h0ltk, hb1, hsum_half]
    ring
  · -- Endpoint (false, false) = m00
    simp only [phaseEndpointMass, recipeB, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil,
      Fin.val_zero, Fin.val_last]
    have hb1 : ∀ j : Fin (k - 1), (0 ≠ j.val + 1) ∧ (k ≠ j.val + 1) := fun j => by omega
    simp [h0k, hk0, h0ltk, hb1, hsum_half]
    ring
  · -- Endpoint (true, false) = m10
    simp only [phaseEndpointMass, recipeB, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil,
      Fin.val_zero, Fin.val_last]
    have hb1 : ∀ j : Fin (k - 1), k ≠ j.val + 1 := fun j => by omega
    simp [h0k, hk0, h0ltk, hb1]
    linarith
  · -- Endpoint (false, true) = m01
    simp only [phaseEndpointMass, recipeB, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil,
      Fin.val_zero, Fin.val_last]
    have hb1 : ∀ j : Fin (k - 1), k ≠ j.val + 1 := fun j => by omega
    simp [h0k, hk0, h0ltk, hb1]
    linarith
  · -- Step change mass at every `i : Fin k` equals `chainQ i`
    intro i
    simp only [phaseChangeMass, recipeB, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil]
    have hc0 : (decide (i.castSucc.val = 0) ≠ decide (i.succ.val = 0)) ↔ i.val = 0 := by
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]; omega
    have hc0' : (decide (i.castSucc.val ≠ 0) ≠ decide (i.succ.val ≠ 0)) ↔ i.val = 0 := by
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]; omega
    have hck : (decide (i.castSucc.val < k) ≠ decide (i.succ.val < k)) ↔ i.val + 1 = k := by
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]; have := i.isLt; omega
    have hck' : (decide (i.castSucc.val = k) ≠ decide (i.succ.val = k)) ↔ i.val + 1 = k := by
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]; have := i.isLt; omega
    have hb_iff : ∀ j : Fin (k - 1),
        (decide (i.castSucc.val ≠ j.val + 1) ≠ decide (i.succ.val ≠ j.val + 1)) ↔
          (j.val + 1 = i.val ∨ j.val = i.val) := by
      intro j
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]; omega
    have hb0_iff : ∀ j : Fin (k - 1),
        (decide (i.castSucc.val = j.val + 1) ≠ decide (i.succ.val = j.val + 1)) ↔
          (j.val + 1 = i.val ∨ j.val = i.val) := by
      intro j
      simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]; omega
    simp only [decide_eq_true_eq, hc0, hc0', hck, hck', hb_iff, hb0_iff, ne_eq,
      not_true_eq_false, ↓reduceIte, add_zero]
    have hblips :
        (∑ j : Fin (k - 1), if j.val + 1 = i.val ∨ j.val = i.val then w j / 2 else 0) +
        (∑ j : Fin (k - 1), if j.val + 1 = i.val ∨ j.val = i.val then w j / 2 else 0) =
        (if h : 0 < i.val then w ⟨i.val - 1, by omega⟩ else 0) +
        (if h : i.val + 1 < k then w ⟨i.val, by omega⟩ else 0) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin (k - 1),
          ((if j.val + 1 = i.val ∨ j.val = i.val then w j / 2 else 0) +
           (if j.val + 1 = i.val ∨ j.val = i.val then w j / 2 else 0)) =
          (if j.val + 1 = i.val then w j else 0) + (if j.val = i.val then w j else 0) := by
        intro j
        by_cases h1 : j.val + 1 = i.val
        · have h2 : j.val ≠ i.val := by omega
          simp [h1, h2]
        · by_cases h2 : j.val = i.val
          · simp [h2]
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · by_cases hi : 0 < i.val
        · simp only [hi, ↓reduceDIte]
          have hfilt : (univ.filter fun j : Fin (k - 1) => j.val + 1 = i.val) = {⟨i.val - 1, by omega⟩} := by
            ext j; simp [Fin.ext_iff]; omega
          rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
        · simp only [hi, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro j _; simp [show j.val + 1 ≠ i.val by omega]
      · by_cases hi : i.val + 1 < k
        · simp only [hi, ↓reduceDIte]
          have hfilt : (univ.filter fun j : Fin (k - 1) => j.val = i.val) = {⟨i.val, by omega⟩} := by
            ext j; simp [Fin.ext_iff]
          rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
        · simp only [hi, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro j _; have := j.isLt; simp [show j.val ≠ i.val by omega]
    have hP_left : chainP hk h1 h2 w i.castSucc =
        (if i.val = 0 then h1 else 0) + (if h : 0 < i.val then w ⟨i.val - 1, by omega⟩ else 0) := by
      unfold chainP
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · have hpos : 0 < i.val := by omega
        have hlt : i.val < k := i.isLt
        simp only [Fin.val_castSucc, hi0, ↓reduceIte, hlt, hpos, ↓reduceDIte, zero_add]
    have hP_right : chainP hk h1 h2 w i.succ =
        (if i.val + 1 = k then h2 else 0) + (if h : i.val + 1 < k then w ⟨i.val, by omega⟩ else 0) := by
      unfold chainP
      have hne0 : ¬ (i.val + 1 = 0) := by omega
      by_cases hik : i.val + 1 = k
      · simp [hik, hk0]
      · have hlt : i.val + 1 < k := by have := i.isLt; omega
        simp only [Fin.val_succ, hne0, ↓reduceIte, hlt, ↓reduceDIte, hik, zero_add]
        rfl
    have hfirst : (if i.val = 0 then u1 else 0) + (if i.val = 0 then h1 - u1 else 0) =
        if i.val = 0 then h1 else 0 := by split_ifs <;> ring
    have hlast : (if i.val + 1 = k then u2 else 0) + (if i.val + 1 = k then h2 - u2 else 0) =
        if i.val + 1 = k then h2 else 0 := by split_ifs <;> ring
    unfold chainQ
    rw [hP_left, hP_right]
    dsimp only [u1, u2] at hfirst hlast
    linarith
  · -- Interior marginal `phaseOneMass L j = 1 / 3` for `0 < j.val < k`
    intro j hj0 hjk
    simp only [phaseOneMass, recipeB, list_filter_map_fst_append, list_filter_map_fst_cons,
      list_filter_map_fst_ofFn, List.filter_nil, List.map_nil, List.sum_nil]
    have hne0 : j.val ≠ 0 := by omega
    have hnek : j.val ≠ k := by omega
    simp [hne0, hjk, hnek]
    have hblips :
        (∑ r : Fin (k - 1), if j.val = r.val + 1 then 0 else w r / 2) +
        (∑ r : Fin (k - 1), if j.val = r.val + 1 then w r / 2 else 0) = rho / 2 := by
      rw [← Finset.sum_add_distrib, ← hsum_half]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : j.val = r.val + 1 <;> simp [h]
    dsimp only [u1, u2, S0, Sk, rho] at hblips ⊢
    linarith

/-! ## 4. Unified Outcome Distribution and Full Chain Closure Theorem -/

/-- A chain outcome of a `k`-child SP block:
- `RD y`: rails differ (`r₁ = 1, r₂ = 0`), with colour vector `y : Fin (k + 1) → Bool`;
- `RR π`: rails equal (`r₁ = r₂ = 1`), with unique matching vertex `π : Fin (k + 1)`. -/
inductive ChainOutcome (k : ℕ) : Type
  | RD : (Fin (k + 1) → Bool) → ChainOutcome k
  | RR : Fin (k + 1) → ChainOutcome k

/-- Convert a phase vector `s` to a colour vector `y_i = s_i ⊕ (i mod 2)`. -/
def phaseToColor {k : ℕ} (s : Fin (k + 1) → Bool) (i : Fin (k + 1)) : Bool :=
  xor (s i) (decide (i.val % 2 = 1))

/-- Uniform parent state produced by a `ChainOutcome k`. -/
def outcomeParentState {k : ℕ} : ChainOutcome k → UniformState
  | .RD y =>
    match y 0, y (Fin.last k) with
    | true,  true  => .Eq1
    | false, false => .Eq2
    | true,  false => .Deq
    | false, true  => .Dx
  | .RR p =>
    if p.val = 0 then .h1
    else if p.val = k then .h2
    else .RJ

/-- Uniform child state of child `i : Fin k` in its own rotated frame (for non-edge child). -/
def outcomeChildState {k : ℕ} (i : Fin k) : ChainOutcome k → UniformState
  | .RD y =>
    match y i.castSucc, y i.succ with
    | true,  false => .Deq
    | false, true  => .Dx
    | true,  true  => .h1
    | false, false => .h2
  | .RR p =>
    if p = i.castSucc then .Eq1
    else if p = i.succ then .Eq2
    else .RJ

/-- Whether interior angle `(x_{j+1}, r₁)` (for `r = true`) or `(x_{j+1}, r₂)` (`r = false`)
is monochromatic in a `ChainOutcome k` (for `j : Fin (k - 1)`, interior vertex `j.val + 1`). -/
def outcomeInteriorMono {k : ℕ} (j : Fin (k - 1)) (r : Bool) : ChainOutcome k → Bool
  | .RD y => decide (y ⟨j.val + 1, by omega⟩ = r)
  | .RR p => decide (p.val = j.val + 1)

/-- Total mass of an outcome list satisfying a Boolean predicate. -/
def outcomeMass {k : ℕ} (Ω : List (ℚ × ChainOutcome k)) (pred : ChainOutcome k → Bool) : ℚ :=
  ((Ω.filter fun x => pred x.2).map Prod.fst).sum

/-- Parent boundary-state law induced by outcome distribution `Ω`. -/
def parentLaw {k : ℕ} (Ω : List (ℚ × ChainOutcome k)) (s : UniformState) : ℚ :=
  outcomeMass Ω fun o => decide (outcomeParentState o = s)

/-- Child `i`'s boundary-state law induced by outcome distribution `Ω`. -/
def childLaw {k : ℕ} (Ω : List (ℚ × ChainOutcome k)) (i : Fin k) (s : UniformState) : ℚ :=
  outcomeMass Ω fun o => decide (outcomeChildState i o = s)

/-- Interior angle mono probability for interior vertex `j : Fin (k - 1)` and rail `r : Bool`. -/
def interiorAngleMono {k : ℕ} (Ω : List (ℚ × ChainOutcome k)) (j : Fin (k - 1)) (r : Bool) : ℚ :=
  outcomeMass Ω (outcomeInteriorMono j r)

/-- Combine a phase distribution `L` (RD outcomes) with the RR outcomes weighted by `chainP`. -/
def buildChainOutcomes {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ)
    (L : PhaseDist k) : List (ℚ × ChainOutcome k) :=
  List.ofFn (fun p : Fin (k + 1) => (chainP hk h1 h2 w p, ChainOutcome.RR p)) ++
  L.map (fun x => (x.1, ChainOutcome.RD (phaseToColor x.2)))

private lemma phaseToColor_zero {k : ℕ} (s : Fin (k + 1) → Bool) :
    phaseToColor s 0 = s 0 := by
  simp [phaseToColor]

private lemma phaseToColor_last {k : ℕ} (s : Fin (k + 1) → Bool) :
    phaseToColor s (Fin.last k) = xor (s (Fin.last k)) (decide (k % 2 = 1)) := by
  simp [phaseToColor, Fin.last]

private lemma phaseToColor_eq_iff_phase_ne {k : ℕ} (s : Fin (k + 1) → Bool) (i : Fin k) :
    (phaseToColor s i.castSucc = phaseToColor s i.succ) ↔ (s i.castSucc ≠ s i.succ) := by
  simp only [phaseToColor, Fin.val_castSucc, Fin.val_succ]
  cases s i.castSucc <;> cases s i.succ <;>
    by_cases h : i.val % 2 = 1 <;> simp [h, show (i.val + 1) % 2 = 1 ↔ i.val % 2 ≠ 1 by omega]

private lemma outcomeMass_build {k : ℕ} (hk : 2 ≤ k) (h1 h2 : ℚ) (w : Fin (k - 1) → ℚ)
    (L : PhaseDist k) (pred : ChainOutcome k → Bool) :
    outcomeMass (buildChainOutcomes hk h1 h2 w L) pred =
      (∑ p : Fin (k + 1), if pred (.RR p) then chainP hk h1 h2 w p else 0) +
      ((L.filter fun x => pred (.RD (phaseToColor x.2))).map Prod.fst).sum := by
  unfold outcomeMass buildChainOutcomes
  rw [list_filter_map_fst_append, list_filter_map_fst_ofFn]
  congr 1
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons]
    cases h : pred (.RD (phaseToColor hd.2)) <;> simp [ih]

private lemma list_filter_sum_compl {α : Type*} (L : List (ℚ × α)) (p : ℚ × α → Bool) :
    ((L.filter p).map Prod.fst).sum + ((L.filter fun x => !p x).map Prod.fst).sum =
      (L.map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : p hd <;> simp <;> linarith

private lemma list_filter_sum_partition4 {α : Type*} (L : List (ℚ × α)) (f : α → Bool × Bool) :
    ((L.filter fun x => decide (f x.2 = (true, true))).map Prod.fst).sum +
    ((L.filter fun x => decide (f x.2 = (false, false))).map Prod.fst).sum +
    ((L.filter fun x => decide (f x.2 = (true, false))).map Prod.fst).sum +
    ((L.filter fun x => decide (f x.2 = (false, true))).map Prod.fst).sum =
      (L.map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    rcases h : f hd.2 with ⟨a, b⟩
    cases a <;> cases b <;> simp <;> linarith

private lemma list_filter_congr {α : Type*} (L : List (ℚ × α)) {p q : ℚ × α → Bool}
    (hpq : ∀ x, p x = q x) :
    ((L.filter p).map Prod.fst).sum = ((L.filter q).map Prod.fst).sum := by
  rw [List.filter_congr fun x _ => hpq x]

private lemma list_filter_sum_add {α : Type*} (L : List (ℚ × α)) (p q r : ℚ × α → Bool)
    (hpqr : ∀ x, (if p x then (1 : ℚ) else 0) + (if q x then 1 else 0) = if r x then 1 else 0) :
    ((L.filter p).map Prod.fst).sum + ((L.filter q).map Prod.fst).sum =
      ((L.filter r).map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons]
    have h := hpqr hd
    cases hp : p hd <;> cases hq : q hd <;> cases hr : r hd <;>
      simp [hp, hq, hr] at h ⊢ <;> linarith

/-- **Wave 18D Master Chain Closure Theorem (SP Medials Closing Law & Both-Axes Marked Parity):**
For EVERY chain length `k ≥ 2`, EVERY demanded law `μ` with `InGp μ ∨ μ = nuClosing`, and EVERY
connector weight vector `w : Fin (k - 1) → ℚ` (`w ≥ 0`, `∑ w = μ .RJ`), there exists an explicit
finite nonnegative outcome law `Ω` (built from Recipe A or Recipe B) such that:
1. `parentLaw Ω s = μ s` for every `s : UniformState`;
2. `InGp (childLaw Ω i)` for every child `i : Fin k` (hence every child also satisfies both-axes
   Marked Parity: `Pr[rails differ] = 2/3` and `Pr[ends differ] = 2/3`!);
3. Every interior angle `(x_{j+1}, r₁)` and `(x_{j+1}, r₂)` (`j : Fin (k - 1)`) is monochromatic
   with probability identically `1/3 + w j ≥ 1/3` (edge load `≤ 2/3`). -/
theorem sp_closing_law_chain_closure {k : ℕ} (hk : 2 ≤ k)
    (μ : UniformState → ℚ) (hμ : InGp μ ∨ μ = nuClosing)
    (w : Fin (k - 1) → ℚ) (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j : Fin (k - 1), w j = μ .RJ) :
    ∃ Ω : List (ℚ × ChainOutcome k),
      (∀ x ∈ Ω, 0 ≤ x.1) ∧
      (∀ s : UniformState, parentLaw Ω s = μ s) ∧
      (∀ i : Fin k, InGp (childLaw Ω i)) ∧
      (∀ j : Fin (k - 1), ∀ r : Bool, interiorAngleMono Ω j r = 1 / 3 + w j) := by
  -- Extract common facts for `InGp μ ∨ μ = nuClosing`.
  have hfacts :
      (∀ s, 0 ≤ μ s) ∧ μ .J = 0 ∧ μ .EJ = 0 ∧
      μ .Eq1 + μ .Eq2 + μ .Deq + μ .Dx = 2 / 3 ∧
      μ .h1 + μ .h2 + μ .RJ = 1 / 3 ∧
      1 / 3 ≤ portMonoE1R1 μ ∧ 1 / 3 ≤ portMonoE1R2 μ ∧
      1 / 3 ≤ portMonoE2R1 μ ∧ 1 / 3 ≤ portMonoE2R2 μ := by
    rcases hμ with hGp | rfl
    · have hid := hGp.identities
      exact ⟨hGp.1, hGp.2.2.1, hGp.2.2.2.1, hGp.2.2.2.2.2.1, by linarith [hid.1],
        hGp.2.2.2.2.2.2.1, hGp.2.2.2.2.2.2.2.1, hGp.2.2.2.2.2.2.2.2.1, hGp.2.2.2.2.2.2.2.2.2⟩
    · refine ⟨nuClosing_nonneg, rfl, rfl, by norm_num [nuClosing], by norm_num [nuClosing], ?_, ?_, ?_, ?_⟩
      all_goals norm_num [portMonoE1R1, portMonoE1R2, portMonoE2R1, portMonoE2R2, nuClosing]
  obtain ⟨hnn, hJ, hEJ, hRD_tot, hRR_tot, hp1, hp2, hp3, hp4⟩ := hfacts
  -- Define phase endpoint masses `(m11, m00, m10, m01)` based on parity of `k`.
  let odd : Bool := decide (k % 2 = 1)
  let m11 : ℚ := if odd then μ .Deq else μ .Eq1
  let m00 : ℚ := if odd then μ .Dx  else μ .Eq2
  let m10 : ℚ := if odd then μ .Eq1 else μ .Deq
  let m01 : ℚ := if odd then μ .Eq2 else μ .Dx
  have hport0_lo : 1 / 3 - μ .h1 ≤ m11 + m10 := by
    dsimp only [m11, m10]; unfold portMonoE1R1 at hp1; split_ifs <;> linarith
  have hport0_hi : m11 + m10 ≤ 1 / 3 + μ .h1 := by
    dsimp only [m11, m10]; unfold portMonoE1R2 at hp2; split_ifs <;> linarith
  have hportk_lo : 1 / 3 - μ .h2 ≤ m11 + m01 := by
    dsimp only [m11, m01]; unfold portMonoE2R1 at hp3; unfold portMonoE2R2 at hp4; split_ifs <;> linarith
  have hportk_hi : m11 + m01 ≤ 1 / 3 + μ .h2 := by
    dsimp only [m11, m01]; unfold portMonoE2R1 at hp3; unfold portMonoE2R2 at hp4; split_ifs <;> linarith
  have hQsum : ∑ i : Fin k, chainQ hk (μ .h1) (μ .h2) w i = 2 / 3 - (μ .h1 + μ .h2) := by
    rw [chainQ_sum, hwsum]; linarith
  -- Construct a valid `PhaseDist k` via Recipe A or Recipe B depending on `(hμ, odd)`.
  have hexPhase : ∃ L : PhaseDist k,
      (∀ x ∈ L, 0 ≤ x.1) ∧
      phaseEndpointMass L true true = m11 ∧
      phaseEndpointMass L false false = m00 ∧
      phaseEndpointMass L true false = m10 ∧
      phaseEndpointMass L false true = m01 ∧
      (∀ i : Fin k, phaseChangeMass L i = chainQ hk (μ .h1) (μ .h2) w i) ∧
      (∀ j : Fin (k + 1), 0 < j.val → j.val < k → phaseOneMass L j = 1 / 3) := by
    rcases hμ with hGp | rfl
    · have hid := hGp.identities
      by_cases hodd : odd = true
      · -- `InGp` with `k` odd → Recipe B!
        refine ⟨recipeB hk (μ .h1) (μ .h2) w m11 m00 m10 m01,
          recipeB_valid hk (μ .h1) (μ .h2) w m11 m00 m10 m01 hw
            hport0_lo hport0_hi hportk_lo hportk_hi ?_ ?_ ?_⟩
        · simp only [m10, m01, hodd, ↓reduceIte]; exact hGp.2.2.2.2.1
        · simp only [m11, hodd, ↓reduceIte]; rw [hwsum]; linarith [hid.2.1, hnn .RJ]
        · simp only [m00, hodd, ↓reduceIte]; rw [hwsum]; linarith [hid.2.2.1, hnn .RJ]
      · -- `InGp` with `k` even → Recipe A!
        have heven : odd = false := Bool.eq_false_iff.mpr hodd
        refine ⟨recipeA hk (μ .h1) (μ .h2) w m11 m00 m10 m01,
          recipeA_valid hk (μ .h1) (μ .h2) w m11 m00 m10 m01 (hnn .h1) (hnn .h2) hw
            (by simp only [m11, heven, Bool.false_eq_true, ↓reduceIte]; exact hnn .Eq1)
            (by simp only [m00, heven, Bool.false_eq_true, ↓reduceIte]; exact hnn .Eq2)
            hport0_lo hport0_hi hportk_lo hportk_hi ?_⟩
        simp only [m10, m01, heven, Bool.false_eq_true, ↓reduceIte]
        rw [hQsum]; linarith [hGp.2.2.2.2.1, hGp.2.2.2.2.2.1]
    · by_cases hodd : odd = true
      · -- `nuClosing` with `k` odd → Recipe A!
        refine ⟨recipeA hk (nuClosing .h1) (nuClosing .h2) w m11 m00 m10 m01,
          recipeA_valid hk (nuClosing .h1) (nuClosing .h2) w m11 m00 m10 m01
            (by norm_num [nuClosing]) (by norm_num [nuClosing]) hw
            (by simp only [m11, hodd, ↓reduceIte]; norm_num [nuClosing])
            (by simp only [m00, hodd, ↓reduceIte]; norm_num [nuClosing])
            hport0_lo hport0_hi hportk_lo hportk_hi ?_⟩
        simp only [m10, m01, hodd, ↓reduceIte]
        rw [hQsum]; norm_num [nuClosing]
      · -- `nuClosing` with `k` even → Recipe B!
        have heven : odd = false := Bool.eq_false_iff.mpr hodd
        refine ⟨recipeB hk (nuClosing .h1) (nuClosing .h2) w m11 m00 m10 m01,
          recipeB_valid hk (nuClosing .h1) (nuClosing .h2) w m11 m00 m10 m01 hw
            hport0_lo hport0_hi hportk_lo hportk_hi ?_ ?_ ?_⟩
        · simp only [m10, m01, heven, Bool.false_eq_true, ↓reduceIte]; norm_num [nuClosing]
        · simp only [m11, heven, Bool.false_eq_true, ↓reduceIte]; rw [hwsum]; norm_num [nuClosing]
        · simp only [m00, heven, Bool.false_eq_true, ↓reduceIte]; rw [hwsum]; norm_num [nuClosing]
  obtain ⟨L, hLnn, hL11, hL00, hL10, hL01, hLchg, hLone⟩ := hexPhase
  have hLtot : phaseTotalMass L = 2 / 3 := by
    have hp := list_filter_sum_partition4 L (fun s => (s 0, s (Fin.last k)))
    have h1 : ((L.filter fun x => decide ((x.2 0, x.2 (Fin.last k)) = (true, true))).map Prod.fst).sum = m11 := by
      simpa [phaseEndpointMass] using hL11
    have h2 : ((L.filter fun x => decide ((x.2 0, x.2 (Fin.last k)) = (false, false))).map Prod.fst).sum = m00 := by
      simpa [phaseEndpointMass] using hL00
    have h3 : ((L.filter fun x => decide ((x.2 0, x.2 (Fin.last k)) = (true, false))).map Prod.fst).sum = m10 := by
      simpa [phaseEndpointMass] using hL10
    have h4 : ((L.filter fun x => decide ((x.2 0, x.2 (Fin.last k)) = (false, true))).map Prod.fst).sum = m01 := by
      simpa [phaseEndpointMass] using hL01
    have hm_sum : m11 + m00 + m10 + m01 = 2 / 3 := by
      dsimp only [m11, m00, m10, m01]; split_ifs <;> linarith
    unfold phaseTotalMass; linarith
  let Ω := buildChainOutcomes hk (μ .h1) (μ .h2) w L
  -- Helper: endpoint RD marginal `Pr[RD, y_0 = a, y_k = b]`.
  have hRD_end : ∀ (a b : Bool),
      ((L.filter fun x => decide (phaseToColor x.2 0 = a ∧ phaseToColor x.2 (Fin.last k) = b)).map Prod.fst).sum =
      match a, b with
      | true,  true  => μ .Eq1
      | false, false => μ .Eq2
      | true,  false => μ .Deq
      | false, true  => μ .Dx := by
    intro a b
    have heq : ∀ x : ℚ × (Fin (k + 1) → Bool),
        decide (phaseToColor x.2 0 = a ∧ phaseToColor x.2 (Fin.last k) = b) =
        decide (x.2 0 = a ∧ x.2 (Fin.last k) = xor b odd) := by
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, phaseToColor_zero, phaseToColor_last, odd]
      cases x.2 (Fin.last k) <;> cases b <;> cases decide (k % 2 = 1) <;> simp
    rw [list_filter_congr L heq]
    cases hodd : odd
    · cases a <;> cases b
      · simpa [phaseEndpointMass, m00, hodd] using hL00
      · simpa [phaseEndpointMass, m01, hodd] using hL01
      · simpa [phaseEndpointMass, m10, hodd] using hL10
      · simpa [phaseEndpointMass, m11, hodd] using hL11
    · cases a <;> cases b
      · simpa [phaseEndpointMass, m01, hodd] using hL01
      · simpa [phaseEndpointMass, m00, hodd] using hL00
      · simpa [phaseEndpointMass, m11, hodd] using hL11
      · simpa [phaseEndpointMass, m10, hodd] using hL10
  -- Helper: `Pr[RD, y_j = r]` for any `j : Fin (k + 1)` and `r : Bool`.
  have hRD_pos : ∀ (j : Fin (k + 1)) (r : Bool),
      ((L.filter fun x => decide (phaseToColor x.2 j = r)).map Prod.fst).sum =
        if j.val = 0 then (if r then μ .Eq1 + μ .Deq else μ .Eq2 + μ .Dx)
        else if j.val = k then (if r then μ .Eq1 + μ .Dx else μ .Eq2 + μ .Deq)
        else 1 / 3 := by
    intro j r
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      simp only [Fin.val_zero, ↓reduceIte]
      have hsplit : ∀ (b : Bool),
          ((L.filter fun x => decide (phaseToColor x.2 0 = b ∧ phaseToColor x.2 (Fin.last k) = true)).map Prod.fst).sum +
          ((L.filter fun x => decide (phaseToColor x.2 0 = b ∧ phaseToColor x.2 (Fin.last k) = false)).map Prod.fst).sum =
          ((L.filter fun x => decide (phaseToColor x.2 0 = b)).map Prod.fst).sum := fun b =>
        list_filter_sum_add L _ _ _ fun x => by
          cases phaseToColor x.2 0 <;> cases phaseToColor x.2 (Fin.last k) <;> cases b <;> norm_num
      rw [← hsplit r, hRD_end r true, hRD_end r false]
      cases r
      · simp [add_comm]
      · simp
    · by_cases hjk : j.val = k
      · have hj_eq : j = Fin.last k := Fin.ext hjk
        subst hj_eq
        simp only [Fin.val_last, show k ≠ 0 by omega, ↓reduceIte]
        have hsplit : ∀ (b : Bool),
            ((L.filter fun x => decide (phaseToColor x.2 0 = true ∧ phaseToColor x.2 (Fin.last k) = b)).map Prod.fst).sum +
            ((L.filter fun x => decide (phaseToColor x.2 0 = false ∧ phaseToColor x.2 (Fin.last k) = b)).map Prod.fst).sum =
            ((L.filter fun x => decide (phaseToColor x.2 (Fin.last k) = b)).map Prod.fst).sum := fun b =>
          list_filter_sum_add L _ _ _ fun x => by
            cases phaseToColor x.2 0 <;> cases phaseToColor x.2 (Fin.last k) <;> cases b <;> norm_num
        rw [← hsplit r, hRD_end true r, hRD_end false r]
        cases r
        · simp [add_comm]
        · simp
      · have hpos : 0 < j.val := by omega
        have hlt : j.val < k := by have := j.isLt; omega
        simp only [hj0, hjk, ↓reduceIte]
        have hOne := hLone j hpos hlt
        have hCompl := list_filter_sum_compl L (fun x => x.2 j)
        have heq_t : ∀ x : ℚ × (Fin (k + 1) → Bool),
            decide (phaseToColor x.2 j = r) =
            if xor r (decide (j.val % 2 = 1)) then x.2 j else !(x.2 j) := by
          intro x
          unfold phaseToColor
          generalize x.2 j = a; generalize decide (j.val % 2 = 1) = b
          cases a <;> cases r <;> cases b <;> rfl
        rw [list_filter_congr L heq_t]
        rcases Bool.eq_false_or_eq_true (xor r (decide (j.val % 2 = 1))) with hx | hx <;> rw [hx]
        · simpa [phaseOneMass] using hOne
        · simp only [Bool.false_eq_true, ↓reduceIte]
          unfold phaseOneMass at hOne
          unfold phaseTotalMass at hLtot
          linarith
  -- Helper: total mass of RR outcomes is `1/3`.
  have hPsum : ∑ p : Fin (k + 1), chainP hk (μ .h1) (μ .h2) w p = 1 / 3 := by
    rw [chainP_sum, hwsum]; exact hRR_tot
  refine ⟨Ω, ?_, ?_, ?_, ?_⟩
  · -- 1. Every weight in `Ω` is nonnegative
    intro x hx
    simp only [Ω, buildChainOutcomes, List.mem_append, List.mem_ofFn, List.mem_map] at hx
    rcases hx with ⟨p, rfl⟩ | ⟨y, hy, rfl⟩
    · exact chainP_nonneg hk (hnn .h1) (hnn .h2) hw p
    · exact hLnn y hy
  · -- 2. Parent marginal equals `μ`
    intro s
    unfold parentLaw
    rw [outcomeMass_build]
    have hRD_parent : ∀ (st : UniformState) (p : Bool → Bool → Bool),
        (∀ a b, decide ((match a, b with
          | true, true => UniformState.Eq1 | false, false => .Eq2
          | true, false => .Deq | false, true => .Dx) = st) = p a b) →
        ∀ x : ℚ × (Fin (k + 1) → Bool),
          decide (outcomeParentState (.RD (phaseToColor x.2)) = st) =
            p (phaseToColor x.2 0) (phaseToColor x.2 (Fin.last k)) := fun st p hp x =>
      hp (phaseToColor x.2 0) (phaseToColor x.2 (Fin.last k))
    have hRR_parent_ne : ∀ (st : UniformState),
        st ≠ .h1 → st ≠ .h2 → st ≠ .RJ →
        (∑ p : Fin (k + 1), if decide (outcomeParentState (.RR p) = st) then chainP hk (μ .h1) (μ .h2) w p else 0) = 0 := by
      intro st h1 h2 h3
      apply Finset.sum_eq_zero; intro p _
      have hne : outcomeParentState (.RR p) ≠ st := by
        dsimp only [outcomeParentState]; split_ifs <;> simp [h1.symm, h2.symm, h3.symm]
      simp [hne]
    cases s with
    | Eq1 =>
      rw [hRR_parent_ne .Eq1 (by decide) (by decide) (by decide), zero_add]
      have hpred := hRD_parent .Eq1 (fun a b => decide (a = true ∧ b = true)) (fun a b => by cases a <;> cases b <;> rfl)
      rw [list_filter_congr L hpred, hRD_end true true]
    | Eq2 =>
      rw [hRR_parent_ne .Eq2 (by decide) (by decide) (by decide), zero_add]
      have hpred := hRD_parent .Eq2 (fun a b => decide (a = false ∧ b = false)) (fun a b => by cases a <;> cases b <;> rfl)
      rw [list_filter_congr L hpred, hRD_end false false]
    | Deq =>
      rw [hRR_parent_ne .Deq (by decide) (by decide) (by decide), zero_add]
      have hpred := hRD_parent .Deq (fun a b => decide (a = true ∧ b = false)) (fun a b => by cases a <;> cases b <;> rfl)
      rw [list_filter_congr L hpred, hRD_end true false]
    | Dx =>
      rw [hRR_parent_ne .Dx (by decide) (by decide) (by decide), zero_add]
      have hpred := hRD_parent .Dx (fun a b => decide (a = false ∧ b = true)) (fun a b => by cases a <;> cases b <;> rfl)
      rw [list_filter_congr L hpred, hRD_end false true]
    | h1 =>
      have hRD0 : ((L.filter fun x => decide (outcomeParentState (.RD (phaseToColor x.2)) = .h1)).map Prod.fst).sum = 0 := by
        have hfalse := hRD_parent .h1 (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hfalse]; simp
      rw [hRD0, add_zero]
      have hfilt : (univ.filter fun p : Fin (k + 1) => outcomeParentState (.RR p) = .h1) = {0} := by
        ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_zero]
        by_cases h0 : p.val = 0 <;> by_cases hk' : p.val = k <;> simp [outcomeParentState, h0, hk']
      rw [← Finset.sum_filter]
      have hf2 : (univ.filter fun p : Fin (k + 1) => decide (outcomeParentState (.RR p) = .h1) = true) = {0} := by
        simpa using hfilt
      rw [hf2, Finset.sum_singleton]; simp [chainP]
    | h2 =>
      have hRD0 : ((L.filter fun x => decide (outcomeParentState (.RD (phaseToColor x.2)) = .h2)).map Prod.fst).sum = 0 := by
        have hfalse := hRD_parent .h2 (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hfalse]; simp
      rw [hRD0, add_zero]
      have hfilt : (univ.filter fun p : Fin (k + 1) => outcomeParentState (.RR p) = .h2) = {Fin.last k} := by
        ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_last]
        by_cases h0 : p.val = 0 <;> by_cases hk' : p.val = k <;> simp [outcomeParentState, h0, hk'] <;> omega
      rw [← Finset.sum_filter]
      have hf2 : (univ.filter fun p : Fin (k + 1) => decide (outcomeParentState (.RR p) = .h2) = true) = {Fin.last k} := by
        simpa using hfilt
      rw [hf2, Finset.sum_singleton]; simp [chainP, show k ≠ 0 by omega]
    | RJ =>
      have hRD0 : ((L.filter fun x => decide (outcomeParentState (.RD (phaseToColor x.2)) = .RJ)).map Prod.fst).sum = 0 := by
        have hfalse := hRD_parent .RJ (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hfalse]; simp
      rw [hRD0, add_zero]
      have hk0 : k ≠ 0 := by omega
      have hterm : ∀ p : Fin (k + 1),
          (if decide (outcomeParentState (.RR p) = .RJ) = true then chainP hk (μ .h1) (μ .h2) w p else 0) =
          chainP hk (μ .h1) (μ .h2) w p - (if p = 0 then μ .h1 else 0) - (if p = Fin.last k then μ .h2 else 0) := by
        intro p
        by_cases hp0 : p.val = 0
        · have hp : p = 0 := Fin.ext hp0
          have h0ne : (0 : Fin (k + 1)) ≠ Fin.last k := fun h => hk0 (by simpa [Fin.ext_iff] using h.symm)
          simp [outcomeParentState, hp, h0ne, chainP]
        · by_cases hpk : p.val = k
          · have hp : p = Fin.last k := Fin.ext hpk
            have hkne : Fin.last k ≠ (0 : Fin (k + 1)) := fun h => hk0 (by simpa [Fin.ext_iff] using h)
            simp [outcomeParentState, hp, hkne, chainP, hk0]
          · have hne0 : p ≠ 0 := fun h => hp0 (congrArg Fin.val h)
            have hnek : p ≠ Fin.last k := fun h => hpk (congrArg Fin.val h)
            simp [outcomeParentState, hp0, hpk, hne0, hnek]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
      rw [hPsum]; linarith
    | J =>
      rw [hRR_parent_ne .J (by decide) (by decide) (by decide)]
      have hRD0 : ((L.filter fun x => decide (outcomeParentState (.RD (phaseToColor x.2)) = .J)).map Prod.fst).sum = 0 := by
        have hfalse := hRD_parent .J (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hfalse]; simp
      rw [hRD0, add_zero, hJ]
    | EJ =>
      rw [hRR_parent_ne .EJ (by decide) (by decide) (by decide)]
      have hRD0 : ((L.filter fun x => decide (outcomeParentState (.RD (phaseToColor x.2)) = .EJ)).map Prod.fst).sum = 0 := by
        have hfalse := hRD_parent .EJ (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hfalse]; simp
      rw [hRD0, add_zero, hEJ]
  · -- 3. Every child marginal `childLaw Ω i` belongs to `InGp`!
    intro i
    have hRD_child : ∀ (st : UniformState) (p : Bool → Bool → Bool),
        (∀ a b, decide ((match a, b with
          | true, false => UniformState.Deq | false, true => .Dx
          | true, true => .h1 | false, false => .h2) = st) = p a b) →
        ∀ x : ℚ × (Fin (k + 1) → Bool),
          decide (outcomeChildState i (.RD (phaseToColor x.2)) = st) =
            p (phaseToColor x.2 i.castSucc) (phaseToColor x.2 i.succ) := fun st p hp x =>
      hp (phaseToColor x.2 i.castSucc) (phaseToColor x.2 i.succ)
    have hRR_child_ne : ∀ (st : UniformState),
        st ≠ .Eq1 → st ≠ .Eq2 → st ≠ .RJ →
        (∑ p : Fin (k + 1), if decide (outcomeChildState i (.RR p) = st) then chainP hk (μ .h1) (μ .h2) w p else 0) = 0 := by
      intro st h1 h2 h3
      apply Finset.sum_eq_zero; intro p _
      have hne : outcomeChildState i (.RR p) ≠ st := by
        dsimp only [outcomeChildState]; split_ifs <;> simp [h1.symm, h2.symm, h3.symm]
      simp [hne]
    have hne_i : i.castSucc ≠ i.succ := fun h => by
      have := congrArg Fin.val h; simp at this
    -- Compute each component of `childLaw Ω i`.
    have hc_Eq1 : childLaw Ω i .Eq1 = chainP hk (μ .h1) (μ .h2) w i.castSucc := by
      unfold childLaw; rw [outcomeMass_build]
      have hRD0 : ((L.filter fun x => decide (outcomeChildState i (.RD (phaseToColor x.2)) = .Eq1)).map Prod.fst).sum = 0 := by
        have hf := hRD_child .Eq1 (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hf]; simp
      rw [hRD0, add_zero]
      have hterm : ∀ p : Fin (k + 1),
          (if decide (outcomeChildState i (.RR p) = .Eq1) = true then chainP hk (μ .h1) (μ .h2) w p else 0) =
          if p = i.castSucc then chainP hk (μ .h1) (μ .h2) w p else 0 := by
        intro p
        by_cases h1 : p = i.castSucc
        · simp [outcomeChildState, h1]
        · by_cases h2 : p = i.succ <;> simp [outcomeChildState, h1, h2]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    have hc_Eq2 : childLaw Ω i .Eq2 = chainP hk (μ .h1) (μ .h2) w i.succ := by
      unfold childLaw; rw [outcomeMass_build]
      have hRD0 : ((L.filter fun x => decide (outcomeChildState i (.RD (phaseToColor x.2)) = .Eq2)).map Prod.fst).sum = 0 := by
        have hf := hRD_child .Eq2 (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hf]; simp
      rw [hRD0, add_zero]
      have hterm : ∀ p : Fin (k + 1),
          (if decide (outcomeChildState i (.RR p) = .Eq2) = true then chainP hk (μ .h1) (μ .h2) w p else 0) =
          if p = i.succ then chainP hk (μ .h1) (μ .h2) w p else 0 := by
        intro p
        by_cases h1 : p = i.castSucc
        · subst h1; simp [outcomeChildState, hne_i]
        · by_cases h2 : p = i.succ
          · subst h2; simp [outcomeChildState, hne_i.symm]
          · simp [outcomeChildState, h1, h2]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    have hc_RJ : childLaw Ω i .RJ = 1 / 3 - chainQ hk (μ .h1) (μ .h2) w i := by
      unfold childLaw; rw [outcomeMass_build]
      have hRD0 : ((L.filter fun x => decide (outcomeChildState i (.RD (phaseToColor x.2)) = .RJ)).map Prod.fst).sum = 0 := by
        have hf := hRD_child .RJ (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hf]; simp
      rw [hRD0, add_zero]
      have hterm : ∀ p : Fin (k + 1),
          (if decide (outcomeChildState i (.RR p) = .RJ) = true then chainP hk (μ .h1) (μ .h2) w p else 0) =
          chainP hk (μ .h1) (μ .h2) w p -
          (if p = i.castSucc then chainP hk (μ .h1) (μ .h2) w p else 0) -
          (if p = i.succ then chainP hk (μ .h1) (μ .h2) w p else 0) := by
        intro p
        by_cases h1 : p = i.castSucc
        · subst h1; simp [outcomeChildState, hne_i]
        · by_cases h2 : p = i.succ
          · subst h2; simp [outcomeChildState, hne_i.symm]
          · simp [outcomeChildState, h1, h2]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
      rw [hPsum]; unfold chainQ; ring
    have hc_J : childLaw Ω i .J = 0 := by
      unfold childLaw; rw [outcomeMass_build]
      rw [hRR_child_ne .J (by decide) (by decide) (by decide)]
      have h2 : ((L.filter fun x => decide (outcomeChildState i (.RD (phaseToColor x.2)) = .J)).map Prod.fst).sum = 0 := by
        have hf := hRD_child .J (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hf]; simp
      rw [h2, add_zero]
    have hc_EJ : childLaw Ω i .EJ = 0 := by
      unfold childLaw; rw [outcomeMass_build]
      rw [hRR_child_ne .EJ (by decide) (by decide) (by decide)]
      have h2 : ((L.filter fun x => decide (outcomeChildState i (.RD (phaseToColor x.2)) = .EJ)).map Prod.fst).sum = 0 := by
        have hf := hRD_child .EJ (fun _ _ => false) (fun a b => by cases a <;> cases b <;> rfl)
        rw [list_filter_congr L hf]; simp
      rw [h2, add_zero]
    have hc_RD_pair : ∀ (a b : Bool) (st : UniformState),
        (match a, b with
         | true,  false => UniformState.Deq
         | false, true  => UniformState.Dx
         | true,  true  => UniformState.h1
         | false, false => UniformState.h2) = st →
        childLaw Ω i st =
          ((L.filter fun x => decide (phaseToColor x.2 i.castSucc = a ∧ phaseToColor x.2 i.succ = b)).map Prod.fst).sum := by
      intro a b st hst
      subst hst
      unfold childLaw; rw [outcomeMass_build]
      have hne1 : (match a, b with | true, false => UniformState.Deq | false, true => .Dx | true, true => .h1 | false, false => .h2) ≠ .Eq1 := by
        cases a <;> cases b <;> decide
      have hne2 : (match a, b with | true, false => UniformState.Deq | false, true => .Dx | true, true => .h1 | false, false => .h2) ≠ .Eq2 := by
        cases a <;> cases b <;> decide
      have hne3 : (match a, b with | true, false => UniformState.Deq | false, true => .Dx | true, true => .h1 | false, false => .h2) ≠ .RJ := by
        cases a <;> cases b <;> decide
      rw [hRR_child_ne _ hne1 hne2 hne3, zero_add]
      clear hne1 hne2 hne3
      have hpred := hRD_child
        (match a, b with | true, false => .Deq | false, true => .Dx | true, true => .h1 | false, false => .h2)
        (fun u v => decide (u = a ∧ v = b))
        (fun u v => by cases a <;> cases b <;> cases u <;> cases v <;> rfl)
      exact list_filter_congr L hpred
    have hc_Deq := hc_RD_pair true false .Deq rfl
    have hc_Dx  := hc_RD_pair false true .Dx rfl
    have hc_h1  := hc_RD_pair true true .h1 rfl
    have hc_h2  := hc_RD_pair false false .h2 rfl
    have hc_h_sum : childLaw Ω i .h1 + childLaw Ω i .h2 = chainQ hk (μ .h1) (μ .h2) w i := by
      rw [hc_h1, hc_h2, ← hLchg i]
      unfold phaseChangeMass
      exact list_filter_sum_add L _ _ _ fun x => by
        have hiff := phaseToColor_eq_iff_phase_ne x.2 i
        cases h1 : phaseToColor x.2 i.castSucc <;> cases h2 : phaseToColor x.2 i.succ <;>
          simp [h1, h2] at hiff <;> simp [hiff]
    have hc_RD_sum : childLaw Ω i .Deq + childLaw Ω i .Dx + childLaw Ω i .h1 + childLaw Ω i .h2 = 2 / 3 := by
      rw [hc_Deq, hc_Dx, hc_h1, hc_h2]
      have hp := list_filter_sum_partition4 L (fun s => (phaseToColor s i.castSucc, phaseToColor s i.succ))
      unfold phaseTotalMass at hLtot
      have hp' :
          ((L.filter fun x => decide (phaseToColor x.2 i.castSucc = true ∧ phaseToColor x.2 i.succ = true)).map Prod.fst).sum +
          ((L.filter fun x => decide (phaseToColor x.2 i.castSucc = false ∧ phaseToColor x.2 i.succ = false)).map Prod.fst).sum +
          ((L.filter fun x => decide (phaseToColor x.2 i.castSucc = true ∧ phaseToColor x.2 i.succ = false)).map Prod.fst).sum +
          ((L.filter fun x => decide (phaseToColor x.2 i.castSucc = false ∧ phaseToColor x.2 i.succ = true)).map Prod.fst).sum =
          (L.map Prod.fst).sum := by
        simpa [Prod.mk.injEq] using hp
      linarith
    have hc_nonneg : ∀ s, 0 ≤ childLaw Ω i s := by
      intro s
      unfold childLaw outcomeMass
      have hlist_nn : ∀ l : List (ℚ × ChainOutcome k), (∀ x ∈ l, 0 ≤ x.1) → 0 ≤ (l.map Prod.fst).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (hl hd List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      apply hlist_nn
      intro x hx
      have hxΩ := (List.mem_filter.mp hx).1
      simp only [Ω, buildChainOutcomes, List.mem_append, List.mem_ofFn, List.mem_map] at hxΩ
      rcases hxΩ with ⟨p, rfl⟩ | ⟨y, hy, rfl⟩
      · exact chainP_nonneg hk (hnn .h1) (hnn .h2) hw p
      · exact hLnn y hy
    -- Child port monos are exactly parent angle mono probabilities at `i.castSucc` and `i.succ`!
    have hRD_c_l : ∀ (r : Bool),
        ((L.filter fun x => decide (phaseToColor x.2 i.castSucc = r)).map Prod.fst).sum =
        if r then childLaw Ω i .Deq + childLaw Ω i .h1 else childLaw Ω i .Dx + childLaw Ω i .h2 := by
      intro r
      rw [hc_Deq, hc_Dx, hc_h1, hc_h2]
      cases r
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (list_filter_sum_add L _ _ _ fun x => by
          cases phaseToColor x.2 i.castSucc <;> cases phaseToColor x.2 i.succ <;> norm_num).symm
      · simp only [↓reduceIte]
        exact (list_filter_sum_add L _ _ _ fun x => by
          cases phaseToColor x.2 i.castSucc <;> cases phaseToColor x.2 i.succ <;> norm_num).symm
    have hRD_c_r : ∀ (r : Bool),
        ((L.filter fun x => decide (phaseToColor x.2 i.succ = r)).map Prod.fst).sum =
        if r then childLaw Ω i .Dx + childLaw Ω i .h1 else childLaw Ω i .Deq + childLaw Ω i .h2 := by
      intro r
      rw [hc_Deq, hc_Dx, hc_h1, hc_h2]
      cases r
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (list_filter_sum_add L _ _ _ fun x => by
          cases phaseToColor x.2 i.castSucc <;> cases phaseToColor x.2 i.succ <;> norm_num).symm
      · simp only [↓reduceIte]
        exact (list_filter_sum_add L _ _ _ fun x => by
          cases phaseToColor x.2 i.castSucc <;> cases phaseToColor x.2 i.succ <;> norm_num).symm
    -- Check `chainP i + Pr[RD, y_i = r] ≥ 1/3` for ANY `j : Fin (k + 1)` and `r : Bool`.
    have hangle_ge : ∀ (j : Fin (k + 1)) (r : Bool),
        1 / 3 ≤ chainP hk (μ .h1) (μ .h2) w j +
          ((L.filter fun x => decide (phaseToColor x.2 j = r)).map Prod.fst).sum := by
      intro j r
      rw [hRD_pos j r]
      by_cases hj0 : j.val = 0
      · have hP0 : chainP hk (μ .h1) (μ .h2) w j = μ .h1 := by simp [chainP, hj0]
        rw [hP0]; simp only [hj0, ↓reduceIte]
        unfold portMonoE1R1 at hp1; unfold portMonoE1R2 at hp2
        cases r <;> simp <;> linarith
      · by_cases hjk : j.val = k
        · have hPk : chainP hk (μ .h1) (μ .h2) w j = μ .h2 := by
            simp [chainP, hj0, show ¬ (j.val < k) by omega]
          have hk0 : k ≠ 0 := by omega
          rw [hPk]; simp only [hjk, hk0, ↓reduceIte]
          unfold portMonoE2R1 at hp3; unfold portMonoE2R2 at hp4
          cases r <;> simp <;> linarith
        · simp only [hj0, hjk, ↓reduceIte]
          linarith [chainP_nonneg hk (hnn .h1) (hnn .h2) hw j]
    -- Assemble `InGp (childLaw Ω i)`!
    refine ⟨hc_nonneg, ?_, hc_J, hc_EJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sum_uniformState, hc_Eq1, hc_Eq2, hc_RJ, hc_J, hc_EJ]
      unfold chainQ; linarith
    · rw [hc_Eq1, hc_Eq2, hc_h_sum]; unfold chainQ; ring
    · unfold chainQ at hc_h_sum; linarith
    · -- portMonoE1R1 = Eq1 + Deq + h1
      unfold portMonoE1R1
      have h1 := hangle_ge i.castSucc true
      rw [hRD_c_l true, ← hc_Eq1] at h1
      simp only [↓reduceIte] at h1
      linarith
    · -- portMonoE1R2 = Eq2 + Dx + h1
      unfold portMonoE1R2
      have h1 := hangle_ge i.succ true
      rw [hRD_c_r true, ← hc_Eq2] at h1
      simp only [↓reduceIte] at h1
      linarith
    · -- portMonoE2R1 = Eq1 + Dx + h2
      unfold portMonoE2R1
      have h1 := hangle_ge i.castSucc false
      rw [hRD_c_l false, ← hc_Eq1] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      linarith
    · -- portMonoE2R2 = Eq2 + Deq + h2
      unfold portMonoE2R2
      have h1 := hangle_ge i.succ false
      rw [hRD_c_r false, ← hc_Eq2] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      linarith
  · -- 4. Every interior angle `(x_{j+1}, r)` is mono with probability `1/3 + w j`!
    intro j r
    unfold interiorAngleMono
    rw [outcomeMass_build]
    have hRR : (∑ p : Fin (k + 1), if outcomeInteriorMono j r (.RR p) then chainP hk (μ .h1) (μ .h2) w p else 0) =
        w j := by
      have hterm : ∀ p : Fin (k + 1),
          (if outcomeInteriorMono j r (.RR p) = true then chainP hk (μ .h1) (μ .h2) w p else 0) =
          if p = ⟨j.val + 1, by omega⟩ then chainP hk (μ .h1) (μ .h2) w p else 0 := by
        intro p; simp only [outcomeInteriorMono, decide_eq_true_eq, Fin.ext_iff]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
      simp [chainP, show j.val + 1 < k by omega]
    have hRD : ((L.filter fun x => outcomeInteriorMono j r (.RD (phaseToColor x.2))).map Prod.fst).sum =
        1 / 3 := by
      dsimp only [outcomeInteriorMono]
      have h := hRD_pos ⟨j.val + 1, by omega⟩ r
      simp only [show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ k by omega, ↓reduceIte] at h
      exact h
    rw [hRR, hRD]; ring

/-! ## 5. Wave 18A Theorem 2: 15-State `2-ECSS` SP Operad & 6-Line Single-Point `4/3` Theorem -/

/-- The 15 planar 4-port open `2-ECSS` states: six 2-port (`s_ij`), four 3-port (`t_ijk`),
and five 4-port (`J` = 2-EC, `B1`/`B2` = single 2-vs-2 bridge, `P1`/`P2` = 2 components). -/
inductive TwoECSSState : Type
  | s12 | s23 | s34 | s14 | s13 | s24
  | t123 | t124 | t134 | t234
  | J | B1 | B2 | P1 | P2
  deriving DecidableEq, Repr

instance : Fintype TwoECSSState where
  elems := {.s12, .s23, .s34, .s14, .s13, .s24, .t123, .t124, .t134, .t234, .J, .B1, .B2, .P1, .P2}
  complete := fun x => by cases x <;> decide

theorem sum_twoECSSState (f : TwoECSSState → ℚ) :
    ∑ s : TwoECSSState, f s =
      f .s12 + f .s23 + f .s34 + f .s14 + f .s13 + f .s24 +
      f .t123 + f .t124 + f .t134 + f .t234 +
      f .J + f .B1 + f .B2 + f .P1 + f .P2 := by
  change ∑ s ∈ ({.s12, .s23, .s34, .s14, .s13, .s24, .t123, .t124, .t134, .t234,
    .J, .B1, .B2, .P1, .P2} : Finset TwoECSSState), f s = _
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true]
  ring

/-- Whether clockwise port `i : Fin 4` (`0=NW(1), 1=NE(2), 2=SE(3), 3=SW(4)`) is active in state `s`. -/
def portActive2ECSS (s : TwoECSSState) (i : Fin 4) : Bool :=
  match s, i.val with
  | .s12, 0 | .s12, 1 => true
  | .s23, 1 | .s23, 2 => true
  | .s34, 2 | .s34, 3 => true
  | .s14, 0 | .s14, 3 => true
  | .s13, 0 | .s13, 2 => true
  | .s24, 1 | .s24, 3 => true
  | .t123, 0 | .t123, 1 | .t123, 2 => true
  | .t124, 0 | .t124, 1 | .t124, 3 => true
  | .t134, 0 | .t134, 2 | .t134, 3 => true
  | .t234, 1 | .t234, 2 | .t234, 3 => true
  | .J, _ | .B1, _ | .B2, _ | .P1, _ | .P2, _ => true
  | _, _ => false

/-- Diagonal reflection involution `σ : swap(2 ↔ 4)` conjugating `∘_H` into `∘_V`. -/
def sigmaState : TwoECSSState → TwoECSSState
  | .s12 => .s14 | .s14 => .s12
  | .s23 => .s34 | .s34 => .s23
  | .s13 => .s13 | .s24 => .s24
  | .t123 => .t134 | .t134 => .t123
  | .t124 => .t124 | .t234 => .t234
  | .J => .J
  | .B1 => .B2 | .B2 => .B1
  | .P1 => .P2 | .P2 => .P1

/-- Horizontal mirror `flipH : swap(1 ↔ 2, 3 ↔ 4)`. -/
def flipHState : TwoECSSState → TwoECSSState
  | .s12 => .s12 | .s34 => .s34
  | .s23 => .s14 | .s14 => .s23
  | .s13 => .s24 | .s24 => .s13
  | .t123 => .t124 | .t124 => .t123
  | .t134 => .t234 | .t234 => .t134
  | .J => .J | .B1 => .B1 | .B2 => .B2 | .P1 => .P1 | .P2 => .P2

/-- Vertical mirror `flipV : swap(1 ↔ 4, 2 ↔ 3)`. -/
def flipVState : TwoECSSState → TwoECSSState
  | .s12 => .s34 | .s34 => .s12
  | .s23 => .s23 | .s14 => .s14
  | .s13 => .s24 | .s24 => .s13
  | .t123 => .t234 | .t234 => .t123
  | .t124 => .t134 | .t134 => .t124
  | .J => .J | .B1 => .B1 | .B2 => .B2 | .P1 => .P1 | .P2 => .P2

lemma sigmaState_involutive (s : TwoECSSState) : sigmaState (sigmaState s) = s := by
  cases s <;> rfl

/-- Exact 67-pair horizontal series composition table `A ∘_H B` (`(out, b_top, b_bot)`),
certified invariant across all 100 topological internal-bridge variants in Wave 18A Theorem 1. -/
def transH : TwoECSSState → TwoECSSState → Option (TwoECSSState × Bool × Bool)
  | .B1, .B1 => some (.J, true, true)
  | .B1, .B2 => some (.B2, true, true)
  | .B1, .J => some (.J, true, true)
  | .B1, .P1 => some (.B1, true, true)
  | .B1, .P2 => some (.P2, true, true)
  | .B1, .s14 => some (.s14, true, true)
  | .B1, .t124 => some (.t124, true, true)
  | .B1, .t134 => some (.t134, true, true)
  | .B2, .B1 => some (.B2, true, true)
  | .B2, .B2 => some (.B2, true, true)
  | .B2, .J => some (.B2, true, true)
  | .B2, .P1 => some (.B2, true, true)
  | .B2, .t124 => some (.t124, true, true)
  | .B2, .t134 => some (.t134, true, true)
  | .J, .B1 => some (.J, true, true)
  | .J, .B2 => some (.B2, true, true)
  | .J, .J => some (.J, true, true)
  | .J, .P1 => some (.J, true, true)
  | .J, .P2 => some (.P2, true, true)
  | .J, .s14 => some (.s14, true, true)
  | .J, .t124 => some (.t124, true, true)
  | .J, .t134 => some (.t134, true, true)
  | .P1, .B1 => some (.B1, true, true)
  | .P1, .B2 => some (.B2, true, true)
  | .P1, .J => some (.J, true, true)
  | .P1, .P1 => some (.P1, true, true)
  | .P1, .P2 => some (.P2, true, true)
  | .P1, .s14 => some (.s14, true, true)
  | .P1, .t124 => some (.t124, true, true)
  | .P1, .t134 => some (.t134, true, true)
  | .P2, .B1 => some (.P2, true, true)
  | .P2, .J => some (.P2, true, true)
  | .P2, .P1 => some (.P2, true, true)
  | .s12, .s12 => some (.s12, true, false)
  | .s12, .s13 => some (.s13, true, false)
  | .s12, .t123 => some (.t123, true, false)
  | .s13, .s24 => some (.s12, false, true)
  | .s13, .s34 => some (.s13, false, true)
  | .s13, .t234 => some (.t123, false, true)
  | .s14, .s23 => some (.P2, false, false)
  | .s23, .B1 => some (.s23, true, true)
  | .s23, .J => some (.s23, true, true)
  | .s23, .P1 => some (.s23, true, true)
  | .s24, .s12 => some (.s24, true, false)
  | .s24, .s13 => some (.s34, true, false)
  | .s24, .t123 => some (.t234, true, false)
  | .s34, .s24 => some (.s24, false, true)
  | .s34, .s34 => some (.s34, false, true)
  | .s34, .t234 => some (.t234, false, true)
  | .t123, .B1 => some (.t123, true, true)
  | .t123, .B2 => some (.t123, true, true)
  | .t123, .J => some (.t123, true, true)
  | .t123, .P1 => some (.t123, true, true)
  | .t123, .t124 => some (.s12, true, true)
  | .t123, .t134 => some (.s13, true, true)
  | .t124, .s12 => some (.t124, true, false)
  | .t124, .s13 => some (.t134, true, false)
  | .t124, .t123 => some (.B2, true, false)
  | .t134, .s24 => some (.t124, false, true)
  | .t134, .s34 => some (.t134, false, true)
  | .t134, .t234 => some (.B2, false, true)
  | .t234, .B1 => some (.t234, true, true)
  | .t234, .B2 => some (.t234, true, true)
  | .t234, .J => some (.t234, true, true)
  | .t234, .P1 => some (.t234, true, true)
  | .t234, .t124 => some (.s24, true, true)
  | .t234, .t134 => some (.s34, true, true)
  | _, _ => none

/-- Exact vertical parallel composition table `A ∘_V B = σ(σ(A) ∘_H σ(B))` (`(out, b_left, b_right)`). -/
def transV (a b : TwoECSSState) : Option (TwoECSSState × Bool × Bool) :=
  (transH (sigmaState a) (sigmaState b)).map fun (o, bt, bb) => (sigmaState o, bt, bb)

/-- Kernel-checked operad sanity: exact 67 valid pairs for both `transH` and `transV`. -/
theorem transH_valid_count :
    (Finset.univ.filter fun p : TwoECSSState × TwoECSSState => (transH p.1 p.2).isSome).card = 67 := by
  decide +kernel

theorem transV_valid_count :
    (Finset.univ.filter fun p : TwoECSSState × TwoECSSState => (transV p.1 p.2).isSome).card = 67 := by
  decide +kernel

/-- Boolean port-consistency predicate for `transH`. -/
def transHPortConsistentB (a b : TwoECSSState) : Bool :=
  match transH a b with
  | none => true
  | some (o, bt, bb) =>
    (portActive2ECSS a 1 == bt) && (portActive2ECSS b 0 == bt) &&
    (portActive2ECSS a 2 == bb) && (portActive2ECSS b 3 == bb) &&
    (portActive2ECSS o 0 == portActive2ECSS a 0) &&
    (portActive2ECSS o 1 == portActive2ECSS b 1) &&
    (portActive2ECSS o 2 == portActive2ECSS b 2) &&
    (portActive2ECSS o 3 == portActive2ECSS a 3)

/-- Kernel-checked port-matching & external-port consistency of `transH` across all 225 pairs. -/
theorem transH_port_consistent :
    ∀ a b : TwoECSSState, transHPortConsistentB a b = true := by
  decide +kernel

/-- Kernel-checked `D₂` equivariance (`flipV` and `flipH`) of the 67-entry `transH` operad. -/
theorem transH_D2_equivariant :
    (∀ a b : TwoECSSState,
      transH (flipVState a) (flipVState b) =
        (transH a b).map fun (o, bt, bb) => (flipVState o, bb, bt)) ∧
    (∀ a b : TwoECSSState,
      transH (flipHState b) (flipHState a) =
        (transH a b).map fun (o, bt, bb) => (flipHState o, bt, bb)) := by
  decide +kernel

/-- Marginal usage probability of port `i : Fin 4` under a 15-state distribution `μ`. -/
def portMarginal2ECSS (μ : TwoECSSState → ℚ) (i : Fin 4) : ℚ :=
  ∑ s : TwoECSSState, if portActive2ECSS s i then μ s else 0

/-- Wave 18A Theorem 2's single `D₄`-symmetric 6-state distribution:
`μ* = (1/6)(s13 + s24 + t123 + t124 + t134 + t234)`. -/
def muStar : TwoECSSState → ℚ
  | .s13 | .s24 | .t123 | .t124 | .t134 | .t234 => 1 / 6
  | _ => 0

theorem muStar_isProbLaw : (∀ s, 0 ≤ muStar s) ∧ ∑ s : TwoECSSState, muStar s = 1 := by
  refine ⟨fun s => by cases s <;> norm_num [muStar], ?_⟩
  rw [sum_twoECSSState]; norm_num [muStar]

theorem muStar_D4_invariant (s : TwoECSSState) :
    muStar (sigmaState s) = muStar s ∧
    muStar (flipHState s) = muStar s ∧
    muStar (flipVState s) = muStar s := by
  cases s <;> simp [muStar, sigmaState, flipHState, flipVState]

theorem muStar_no_fourPort :
    muStar .J = 0 ∧ muStar .B1 = 0 ∧ muStar .B2 = 0 ∧ muStar .P1 = 0 ∧ muStar .P2 = 0 := by
  simp [muStar]

theorem muStar_portMarginal_eq_two_thirds (i : Fin 4) :
    portMarginal2ECSS muStar i = 2 / 3 := by
  fin_cases i <;>
    simp only [portMarginal2ECSS, sum_twoECSSState, portActive2ECSS, muStar] <;>
    norm_num

/-- A valid rational operad coupling `π : TwoECSSState → TwoECSSState → ℚ` for transition map
`trans` (`transH` or `transV`), realizing left marginal `μL`, right marginal `μR`, output marginal
`μOut`, and internal gluing-edge loads at most `Lmax`. -/
def IsValidOperadCoupling (trans : TwoECSSState → TwoECSSState → Option (TwoECSSState × Bool × Bool))
    (μL μR μOut : TwoECSSState → ℚ) (Lmax : ℚ)
    (π : TwoECSSState → TwoECSSState → ℚ) : Prop :=
  (∀ a b, 0 ≤ π a b) ∧
  (∀ a b, trans a b = none → π a b = 0) ∧
  (∀ a, ∑ b : TwoECSSState, π a b = μL a) ∧
  (∀ b, ∑ a : TwoECSSState, π a b = μR b) ∧
  (∀ o, ∑ a : TwoECSSState, ∑ b : TwoECSSState,
      (match trans a b with | some (o', _, _) => if o' = o then π a b else 0 | none => 0) = μOut o) ∧
  (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      (match trans a b with | some (_, true, _) => π a b | _ => 0)) ≤ Lmax ∧
  (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      (match trans a b with | some (_, _, true) => π a b | _ => 0)) ≤ Lmax

/-- Wave 18A Theorem 2's deterministic 6-to-6 horizontal bijection coupling. -/
def piStarH : TwoECSSState → TwoECSSState → ℚ
  | .s13,  .t234 => 1 / 6
  | .s24,  .t123 => 1 / 6
  | .t123, .t134 => 1 / 6
  | .t124, .s13  => 1 / 6
  | .t134, .s24  => 1 / 6
  | .t234, .t124 => 1 / 6
  | _, _ => 0

/-- Wave 18A Theorem 2's deterministic 6-to-6 vertical bijection coupling (`σ`-conjugate of `piStarH`). -/
def piStarV (a b : TwoECSSState) : ℚ :=
  piStarH (sigmaState a) (sigmaState b)

private lemma sum_piStarH_weighted (f : TwoECSSState → TwoECSSState → ℚ) :
    (∑ a : TwoECSSState, ∑ b : TwoECSSState, f a b * piStarH a b) =
      (f .s13 .t234 + f .s24 .t123 + f .t123 .t134 +
       f .t124 .s13 + f .t134 .s24 + f .t234 .t124) / 6 := by
  have hrow : ∀ a : TwoECSSState,
      (∑ b : TwoECSSState, f a b * piStarH a b) =
      match a with
      | .s13  => f .s13  .t234 / 6
      | .s24  => f .s24  .t123 / 6
      | .t123 => f .t123 .t134 / 6
      | .t124 => f .t124 .s13  / 6
      | .t134 => f .t134 .s24  / 6
      | .t234 => f .t234 .t124 / 6
      | _ => 0 := by
    intro a
    cases a <;> (simp only [sum_twoECSSState, piStarH]; ring)
  simp_rw [hrow]
  rw [sum_twoECSSState]
  ring

private lemma sum_piStarV_weighted (f : TwoECSSState → TwoECSSState → ℚ) :
    (∑ a : TwoECSSState, ∑ b : TwoECSSState, f a b * piStarV a b) =
      (f .s13 .t234 + f .s24 .t134 + f .t134 .t123 +
       f .t124 .s13 + f .t123 .s24 + f .t234 .t124) / 6 := by
  have hrow : ∀ a : TwoECSSState,
      (∑ b : TwoECSSState, f a b * piStarV a b) =
      match a with
      | .s13  => f .s13  .t234 / 6
      | .s24  => f .s24  .t134 / 6
      | .t134 => f .t134 .t123 / 6
      | .t124 => f .t124 .s13  / 6
      | .t123 => f .t123 .s24  / 6
      | .t234 => f .t234 .t124 / 6
      | _ => 0 := by
    intro a
    cases a <;> (simp only [sum_twoECSSState, piStarV, piStarH, sigmaState]; ring)
  simp_rw [hrow]
  rw [sum_twoECSSState]
  ring

/-- **Wave 18A Theorem 2 (Horizontal Fixed Point at Exact Load `2/3`):**
`μ*` is an exact fixed point of `∘_H` via `piStarH` with both middle edge loads identically `2/3`. -/
theorem muStar_fixed_point_H :
    IsValidOperadCoupling transH muStar muStar muStar (2 / 3) piStarH ∧
    (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      match transH a b with | some (_, true, _) => piStarH a b | _ => 0) = 2 / 3 ∧
    (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      match transH a b with | some (_, _, true) => piStarH a b | _ => 0) = 2 / 3 := by
  have htop : (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      match transH a b with | some (_, true, _) => piStarH a b | _ => 0) = 2 / 3 := by
    have hrew : ∀ a b, (match transH a b with | some (_, true, _) => piStarH a b | _ => 0) =
        (match transH a b with | some (_, true, _) => (1 : ℚ) | _ => 0) * piStarH a b := by
      intro a b; cases transH a b with
      | none => simp
      | some x => rcases x with ⟨o, bt, bb⟩; cases bt <;> simp
    simp_rw [hrew]; rw [sum_piStarH_weighted]; norm_num [transH]
  have hbot : (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      match transH a b with | some (_, _, true) => piStarH a b | _ => 0) = 2 / 3 := by
    have hrew : ∀ a b, (match transH a b with | some (_, _, true) => piStarH a b | _ => 0) =
        (match transH a b with | some (_, _, true) => (1 : ℚ) | _ => 0) * piStarH a b := by
      intro a b; cases transH a b with
      | none => simp
      | some x => rcases x with ⟨o, bt, bb⟩; cases bb <;> simp
    simp_rw [hrew]; rw [sum_piStarH_weighted]; norm_num [transH]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, htop.le, hbot.le⟩, htop, hbot⟩
  · intro a b; cases a <;> cases b <;> norm_num [piStarH]
  · intro a b hnone; cases a <;> cases b <;> simp [transH] at hnone <;> rfl
  · intro a; cases a <;> (simp only [sum_twoECSSState, piStarH, muStar]; norm_num)
  · intro b; cases b <;> (simp only [sum_twoECSSState, piStarH, muStar]; norm_num)
  · intro o
    have hrew : ∀ a b, (match transH a b with | some (o', _, _) => if o' = o then piStarH a b else 0 | none => 0) =
        (match transH a b with | some (o', _, _) => if o' = o then (1 : ℚ) else 0 | none => 0) * piStarH a b := by
      intro a b; cases transH a b with
      | none => simp
      | some x => rcases x with ⟨o', bt, bb⟩; dsimp only; split_ifs <;> simp
    simp_rw [hrew]; rw [sum_piStarH_weighted]
    cases o <;> simp only [transH, muStar, ↓reduceIte, reduceCtorEq] <;> norm_num

/-- **Wave 18A Theorem 2 (Vertical Fixed Point at Exact Load `2/3`):**
`μ*` is an exact fixed point of `∘_V` via `piStarV` with both middle edge loads identically `2/3`. -/
theorem muStar_fixed_point_V :
    IsValidOperadCoupling transV muStar muStar muStar (2 / 3) piStarV ∧
    (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      match transV a b with | some (_, true, _) => piStarV a b | _ => 0) = 2 / 3 ∧
    (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      match transV a b with | some (_, _, true) => piStarV a b | _ => 0) = 2 / 3 := by
  have htop : (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      match transV a b with | some (_, true, _) => piStarV a b | _ => 0) = 2 / 3 := by
    have hrew : ∀ a b, (match transV a b with | some (_, true, _) => piStarV a b | _ => 0) =
        (match transV a b with | some (_, true, _) => (1 : ℚ) | _ => 0) * piStarV a b := by
      intro a b; cases transV a b with
      | none => simp
      | some x => rcases x with ⟨o, bt, bb⟩; cases bt <;> simp
    simp_rw [hrew]; rw [sum_piStarV_weighted]; norm_num [transV, transH, sigmaState]
  have hbot : (∑ a : TwoECSSState, ∑ b : TwoECSSState,
      match transV a b with | some (_, _, true) => piStarV a b | _ => 0) = 2 / 3 := by
    have hrew : ∀ a b, (match transV a b with | some (_, _, true) => piStarV a b | _ => 0) =
        (match transV a b with | some (_, _, true) => (1 : ℚ) | _ => 0) * piStarV a b := by
      intro a b; cases transV a b with
      | none => simp
      | some x => rcases x with ⟨o, bt, bb⟩; cases bb <;> simp
    simp_rw [hrew]; rw [sum_piStarV_weighted]; norm_num [transV, transH, sigmaState]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, htop.le, hbot.le⟩, htop, hbot⟩
  · intro a b; cases a <;> cases b <;> norm_num [piStarV, piStarH, sigmaState]
  · intro a b hnone; cases a <;> cases b <;> simp [transV, transH, sigmaState] at hnone <;> rfl
  · intro a; cases a <;> (simp only [sum_twoECSSState, piStarV, piStarH, sigmaState, muStar]; norm_num)
  · intro b; cases b <;> (simp only [sum_twoECSSState, piStarV, piStarH, sigmaState, muStar]; norm_num)
  · intro o
    have hrew : ∀ a b, (match transV a b with | some (o', _, _) => if o' = o then piStarV a b else 0 | none => 0) =
        (match transV a b with | some (o', _, _) => if o' = o then (1 : ℚ) else 0 | none => 0) * piStarV a b := by
      intro a b; cases transV a b with
      | none => simp
      | some x => rcases x with ⟨o', bt, bb⟩; dsimp only; split_ifs <;> simp
    simp_rw [hrew]; rw [sum_piStarV_weighted]
    cases o <;> simp only [transV, transH, sigmaState, muStar, Option.map, ↓reduceIte,
      reduceCtorEq] <;> norm_num

/-! ## 6. Inductive Series-Parallel `2-ECSS` Realizability at Exact Load `2/3` (`4/3` Ratio) -/

/-- Binary Series-Parallel medial expression tree built from the single-vertex base block `V₁`
by horizontal series composition `compH` and vertical parallel composition `compV`. -/
inductive SP2ECSSTree : Type
  | leafV1 : SP2ECSSTree
  | compH  : SP2ECSSTree → SP2ECSSTree → SP2ECSSTree
  | compV  : SP2ECSSTree → SP2ECSSTree → SP2ECSSTree

/-- Exact operad realizability of a 15-state distribution `μ` at max internal edge load `≤ Lmax`
on an `SP2ECSSTree`:
- `leafV1` realizes any probability law with zero weight on `{B1, B2, P1, P2}` (`Δ_11`);
- `compH A B` realizes `μ` if there exist `μA, μB` realizable on `A, B` and a valid `transH`
  coupling realizing `μ` at internal gluing load `≤ Lmax`;
- `compV A B` realizes `μ` analogously via `transV`. -/
def Realizes2ECSS : SP2ECSSTree → ℚ → (TwoECSSState → ℚ) → Prop
  | .leafV1, _, μ =>
    (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧ μ .B1 = 0 ∧ μ .B2 = 0 ∧ μ .P1 = 0 ∧ μ .P2 = 0
  | .compH A B, Lmax, μ =>
    ∃ μA μB π, Realizes2ECSS A Lmax μA ∧ Realizes2ECSS B Lmax μB ∧
      IsValidOperadCoupling transH μA μB μ Lmax π
  | .compV A B, Lmax, μ =>
    ∃ μA μB π, Realizes2ECSS A Lmax μA ∧ Realizes2ECSS B Lmax μB ∧
      IsValidOperadCoupling transV μA μB μ Lmax π

/-- **Wave 18A Theorem 2 (Global Inductive `4/3` Theorem for ALL Series-Parallel Medials):**
EVERY Series-Parallel medial tree `T` unconditionally realizes `μ*` at exact max internal edge load
`≤ 2/3` AND every external port marginal identically `2/3` (zero-doubling approximation ratio
`2 * (2/3) = 4/3`)! -/
theorem sp2ECSS_muStar_realizable (T : SP2ECSSTree) :
    Realizes2ECSS T (2 / 3) muStar ∧ ∀ i : Fin 4, portMarginal2ECSS muStar i = 2 / 3 := by
  refine ⟨?_, muStar_portMarginal_eq_two_thirds⟩
  induction T with
  | leafV1 =>
    exact ⟨muStar_isProbLaw.1, muStar_isProbLaw.2,
      muStar_no_fourPort.2.1, muStar_no_fourPort.2.2.1,
      muStar_no_fourPort.2.2.2.1, muStar_no_fourPort.2.2.2.2⟩
  | compH A B ihA ihB =>
    exact ⟨muStar, muStar, piStarH, ihA, ihB, muStar_fixed_point_H.1⟩
  | compV A B ihA ihB =>
    exact ⟨muStar, muStar, piStarV, ihA, ihB, muStar_fixed_point_V.1⟩

end TSP.Wave20
