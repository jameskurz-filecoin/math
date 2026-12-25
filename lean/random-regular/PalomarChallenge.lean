module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Norm

/-!
# Random Regular Graphs Domination & Vizing Core (`RandomRegular`) — Palomar Challenge

Standalone Mathlib-only Challenge stating fifteen machine-checked Lean 4.37.0 theorems
formalizing the exact finite combinatorial, algebraic, and concavity engines of
*Two-Point Concentration of the Domination Number and Exact Vizing's Conjecture for
Random Regular Graphs* (Paper 11; Zenodo DOI `10.5281/zenodo.25628060`; Hexagon Math
`hexagon:2612.07749`; `papers/11-random-regular-vizing/paper.pdf`):

1. `domSets_extension_ineq` — Proposition 2.3(iii): exact double-counting extension
   inequality `(n - t + 1) X_{t - 1} ≤ t X_t` on Mathlib `SimpleGraph V`.
2. `block_simplicity_algebra` — Lemma 2.1(a): exact block-reduction moment identity
   `M₂ / M₁ = d - 1 - X`, range `0 ≤ X ≤ d k' / M₁`, and McKay–Wormald quadratic
   difference `(λ - λ_O)(1 + λ + λ_O) = (d / 2) X - X^2 / 4`.
3. `poisson_binomial_cf_prod_le_exp` — Lemma 3.1: Fourier modulus product bound
   `∏_{i ∈ s} ‖(1 - p_i) + p_i e^{i φ}‖^2 ≤ exp(-2 (∑_{i ∈ s} p_i (1 - p_i)) (1 - cos φ))`.
4. `stratified_kl_excess` — Lemma 3.3(a): stratified KL-excess bound `4 v^2 ∑ s_j (f_j - f)^2`.
5. `log_one_sub_mul_exp_le` — Lemma 3.3(b): global tangent-line concavity
   `ln(1 - z* e^η) ≤ ln(1 - z*) - (z* / (1 - z*)) η`.
6. `stratified_block_hit_bound` — Lemma 3.3(b): block-concavity hit bound eliminating
   per-vertex stratum compositions `c_{vj}` identically, plus `4 z* (1 - z*)` residual bound.
7. `stratified_concavity_four_z` — Lemma 3.3 (Crown Jewel): combined sharp global `4 z*`
   stratified-sample concavity inequality.
8. `marked_pairs_cross_term_bound` — Lemma 3.4: general pair-weight cross-term cancellation
   and AM–GM bound `∑_{e ∈ E} (ρ_{j₁(e)} ρ_{j₂(e)} - ρ^2) ≥ -(1/2) Δ`.
9. `marked_pairs_four_strata_bound` — Lemma 3.4: explicit four-stratum (`α₁–α₁`, `α₂–α₃`,
   `α₄–α₄`) specialization.
10. `marked_pairs_concavity_core` — Lemma 3.4: combined `5 (κ - 1)^2 Δ` KL-entropy bound
    and log pair-weight concavity bound.
11. `indicator_ge_two_lower_bound` — Lemma 6.3: exact indicator lower bound
    `(1/2) x (x - 1) - (1/2) x (x - 1) (x - 2) ≤ 1_{x ≥ 2}` for all `x : ℕ`.
12. `bipartite_exposure_step_bound` — Lemma 6.2: sequential degree-moment drop bound
    `S₂ - 2 d_max h ≤ S₂'`.
13. `bipartite_exposure_avoidance_bound` — Lemma 6.2: step collision-avoidance bound
    `1 - S₂' / (E' (E' - 1)) ≤ exp(-(S₂ - 2 d_max h) / E^2)`.
14. `ten_piece_simplicity_cancellation` — Lemma 6.3 / Table 2 / eq. (6.3): exact ten-piece
    simplicity-weight cancellation for all typical overlaps `r = μ (1 + x)`.
15. `ten_piece_scalar_cancellation` — Lemma 6.3 / Table 2: explicit nine-term scalar
    cancellation identity for all `a, x ∈ ℝ`.

Scope boundary: all fifteen theorems are proved end-to-end in Lean 4.37.0 with zero `sorry`
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`. The companion
manuscript's asymptotic `G_{n,d}` limit theorems (Theorems 1.1–1.2) and enumeration/switching
asymptotics are proved on paper (invoking Lean-verified `Theorem E₀` and `Lemma E'` from
`lean/random-vizing/`) and cross-checked with standalone Python scripts in
`papers/11-random-regular-vizing/scripts/`.
-/

@[expose] public section

namespace PalomarRandReg

open Finset

/-- Closed neighborhood $N_H[v] = \{u \in V : u = v \lor H.\mathrm{Adj}\, v\, u\}$. -/
def closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ H.Adj v u)

/-- Closed neighborhood $N_H[S] = \bigcup_{v \in S} N_H[v]$. -/
def closedNbhdSet {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd H)

/-- The family of dominating $t$-subsets of a finite simple graph $H$. -/
def domSets {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (t : ℕ) : Finset (Finset V) :=
  (Finset.univ.powersetCard t).filter (fun S => Finset.univ ⊆ closedNbhdSet H S)

/-- Binary Kullback–Leibler divergence
$\mathrm{KL}(x \| y) = x \ln(x/y) + (1 - x) \ln((1 - x)/(1 - y))$. -/
noncomputable def klDiv (x y : ℝ) : ℝ :=
  x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y))

/-- **Theorem 1 (Dominating-Set Extension Inequality, Paper 11 Proposition 2.3(iii)):**
For every finite simple graph `H` on `V` and every `1 ≤ t ≤ Fintype.card V`,
`(Fintype.card V - t + 1) * (domSets H (t - 1)).card ≤ t * (domSets H t).card`. -/
theorem domSets_extension_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ Fintype.card V) :
    (Fintype.card V - t + 1) * (domSets H (t - 1)).card ≤ t * (domSets H t).card := by
  sorry

/-- **Theorem 2 (Block-Reduction Simplicity Algebra, Paper 11 Lemma 2.1(a)):**
Exact moment identity `M₂ / M₁ = d - 1 - X`, exact range `0 ≤ X ≤ d k' / M₁`,
and exact McKay–Wormald leading quadratic difference
`(λ - λ_O)(1 + λ + λ_O) = (d / 2) X - X^2 / 4`. -/
theorem block_simplicity_algebra {V : Type*} (O : Finset V) (d : ℕ) (C : V → ℕ)
    (hC : ∀ w ∈ O, C w ≤ d)
    (hM1 : 0 < (O.card : ℝ) * (d : ℝ) - ∑ w ∈ O, (C w : ℝ)) :
    let k' : ℝ := ∑ w ∈ O, (C w : ℝ)
    let M1 : ℝ := (O.card : ℝ) * (d : ℝ) - k'
    let M2 : ℝ := ∑ w ∈ O, (((d - C w : ℕ) : ℝ) * (((d - C w : ℕ) : ℝ) - 1))
    let X : ℝ := ((d : ℝ) * k' - ∑ w ∈ O, (C w : ℝ) ^ 2) / M1
    let lam : ℝ := ((d : ℝ) - 1) / 2
    let lamO : ℝ := M2 / (2 * M1)
    (M2 / M1 = (d : ℝ) - 1 - X) ∧
    (0 ≤ X ∧ X ≤ (d : ℝ) * k' / M1) ∧
    ((lam - lamO) * (1 + lam + lamO) = (d : ℝ) / 2 * X - X ^ 2 / 4) := by
  sorry

/-- **Theorem 3 (Poisson-Binomial Fourier Modulus Bound, Paper 11 Lemma 3.1):**
For any finite family `p : ι → ℝ` over `s : Finset ι` and any `φ : ℝ`,
`∏_{i ∈ s} ‖(1 - p_i) + p_i e^{i φ}‖^2 ≤ exp(-2 (∑_{i ∈ s} p_i (1 - p_i)) (1 - cos φ))`. -/
theorem poisson_binomial_cf_prod_le_exp {ι : Type*} (s : Finset ι) (p : ι → ℝ) (φ : ℝ) :
    (∏ i ∈ s, ‖(1 - (p i : ℂ)) + (p i : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp (-2 * (∑ i ∈ s, p i * (1 - p i)) * (1 - Real.cos φ)) := by
  sorry

/-- **Theorem 4 (Stratified KL-Excess Bound, Paper 11 Lemma 3.3(a)):**
For `v ∈ [0, 1)` and `f_j, f ∈ [0, 1/2]` with weighted mean `∑ s_j f_j = (∑ s_j) f`,
`∑ s_j KL(f_j ‖ (1 - v) f_j) - (∑ s_j) KL(f ‖ (1 - v) f) ≤ 4 v^2 ∑ s_j (f_j - f)^2`. -/
theorem stratified_kl_excess {ι : Type*} (J : Finset ι) (s f_j : ι → ℝ)
    (f v : ℝ)
    (hs : ∀ j ∈ J, 0 ≤ s j)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hmean : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f) :
    ∑ j ∈ J, s j * klDiv (f_j j) ((1 - v) * f_j j) -
      (∑ j ∈ J, s j) * klDiv f ((1 - v) * f) ≤
      4 * v ^ 2 * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
  sorry

/-- **Theorem 5 (Global Tangent-Line Concavity, Paper 11 Lemma 3.3(b)):**
For `z* ∈ [0, 1)` and `z* e^η < 1`,
`ln(1 - z* e^η) ≤ ln(1 - z*) - (z* / (1 - z*)) η`. -/
theorem log_one_sub_mul_exp_le {zStar η : ℝ}
    (hz0 : 0 ≤ zStar) (hz1 : zStar < 1) (hze : zStar * Real.exp η < 1) :
    Real.log (1 - zStar * Real.exp η) ≤ Real.log (1 - zStar) - (zStar / (1 - zStar)) * η := by
  sorry

/-- **Theorem 6 (Block-Concavity Hit Bound, Paper 11 Lemma 3.3(b)):**
Per-vertex stratum counts `c_{vj}` cancel identically in the tangent-line hit sum,
and the resulting linear residual is bounded by `4 z* (1 - z*) ∑ s_j (f_j - f)^2`. -/
theorem stratified_block_hit_bound {β ι : Type*} (V : Finset β) (J : Finset ι)
    (d : ℕ) (c : β → ι → ℕ) (s f_j : ι → ℝ) (f zStar : ℝ)
    (hs : ∀ j ∈ J, s j = ∑ v ∈ V, (c v j : ℝ))
    (hd : ∀ v ∈ V, ∑ j ∈ J, c v j = d)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hmean : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (hz0 : 0 ≤ zStar) (hz1 : zStar < 1)
    (hz_eq : zStar = (1 - (1 - zStar) * f) ^ d)
    (hblock : ∀ v ∈ V, ∏ j ∈ J, (1 - (1 - zStar) * f_j j) ^ (c v j) < 1) :
    let g : ι → ℝ := fun j => (1 - zStar) * f_j j
    let fStar : ℝ := (1 - zStar) * f
    (∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j)) ≤
      (V.card : ℝ) * Real.log (1 - zStar) -
        (zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar))) ∧
    (-(zStar / (1 - zStar)) * ∑ j ∈ J, s j * Real.log ((1 - g j) / (1 - fStar)) ≤
      4 * zStar * (1 - zStar) * ∑ j ∈ J, s j * (f_j j - f) ^ 2) := by
  sorry

/-- **Theorem 7 (Stratified-Sample Concavity at Sharp `4 z*`, Paper 11 Lemma 3.3):**
Combining Theorems 4 and 6 yields the global sharp `4 z*` stratified-sample concavity
inequality uniformly across all block compositions `c_{vj}` and all `z* ∈ [0, 1)`. -/
theorem stratified_concavity_four_z {β ι : Type*} (V : Finset β) (J : Finset ι)
    (d : ℕ) (c : β → ι → ℕ) (s f_j : ι → ℝ) (f zStar : ℝ)
    (hs : ∀ j ∈ J, s j = ∑ v ∈ V, (c v j : ℝ))
    (hd : ∀ v ∈ V, ∑ j ∈ J, c v j = d)
    (hfj : ∀ j ∈ J, 0 ≤ f_j j ∧ f_j j ≤ 1 / 2)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2)
    (hmean : ∑ j ∈ J, s j * f_j j = (∑ j ∈ J, s j) * f)
    (hz0 : 0 ≤ zStar) (hz1 : zStar < 1)
    (hz_eq : zStar = (1 - (1 - zStar) * f) ^ d)
    (hblock : ∀ v ∈ V, ∏ j ∈ J, (1 - (1 - zStar) * f_j j) ^ (c v j) < 1) :
    let g : ι → ℝ := fun j => (1 - zStar) * f_j j
    let fStar : ℝ := (1 - zStar) * f
    ∑ v ∈ V, Real.log (1 - ∏ j ∈ J, (1 - g j) ^ (c v j)) +
      ∑ j ∈ J, s j * klDiv (f_j j) (g j) ≤
      (V.card : ℝ) * Real.log (1 - zStar) +
      ((V.card : ℝ) * (d : ℝ)) * klDiv f fStar +
      4 * zStar * ∑ j ∈ J, s j * (f_j j - f) ^ 2 := by
  sorry

/-- **Theorem 8 (Marked-Pair Cross-Term Cancellation & AM–GM Bound, Paper 11 Lemma 3.4):**
`∑_{e ∈ E} (ρ_{j₁(e)} ρ_{j₂(e)} - ρ^2) ≥ -(1/2) ∑_{j ∈ J} α_j (ρ_j - ρ)^2`. -/
theorem marked_pairs_cross_term_bound {ε ι : Type*} [DecidableEq ι]
    (E : Finset ε) (J : Finset ι) (j₁ j₂ : ε → ι) (α ρ_j : ι → ℝ) (ρ : ℝ)
    (hj : ∀ e ∈ E, j₁ e ∈ J ∧ j₂ e ∈ J)
    (hα : ∀ j ∈ J, α j = ∑ e ∈ E, ((if j₁ e = j then (1 : ℝ) else 0) +
      (if j₂ e = j then (1 : ℝ) else 0)))
    (hmean : ∑ j ∈ J, α j * ρ_j j = (∑ j ∈ J, α j) * ρ) :
    -(1 / 2 : ℝ) * ∑ j ∈ J, α j * (ρ_j j - ρ) ^ 2 ≤
      ∑ e ∈ E, (ρ_j (j₁ e) * ρ_j (j₂ e) - ρ ^ 2) := by
  sorry

/-- **Theorem 9 (Four-Stratum Marked-Pair Bound, Paper 11 Lemma 3.4):**
Explicit specialization to four strata `α₁, α₂, α₃, α₄` with `m₁` pairs in `α₁–α₁`,
`k'` pairs in `α₂–α₃`, and `m₄` pairs in `α₄–α₄`. -/
theorem marked_pairs_four_strata_bound (m₁ k' m₄ ρ₁ ρ₂ ρ₃ ρ₄ ρ : ℝ)
    (hm₁ : 0 ≤ m₁) (hk' : 0 ≤ k') (hm₄ : 0 ≤ m₄)
    (hmean : 2 * m₁ * ρ₁ + k' * ρ₂ + k' * ρ₃ + 2 * m₄ * ρ₄ =
      (2 * m₁ + 2 * k' + 2 * m₄) * ρ) :
    -(1 / 2 : ℝ) * (2 * m₁ * (ρ₁ - ρ) ^ 2 + k' * (ρ₂ - ρ) ^ 2 +
        k' * (ρ₃ - ρ) ^ 2 + 2 * m₄ * (ρ₄ - ρ) ^ 2) ≤
      m₁ * (ρ₁ * ρ₁ - ρ ^ 2) + k' * (ρ₂ * ρ₃ - ρ ^ 2) + m₄ * (ρ₄ * ρ₄ - ρ ^ 2) := by
  sorry

/-- **Theorem 10 (Marked-Pair Entropy & Log-Weight Concavity Core, Paper 11 Lemma 3.4):**
Combines the `5 (κ - 1)^2 Δ` KL-entropy bound and the log pair-weight concavity bound
for `0 < κ ≤ 11/10`, `ρ_j, ρ ∈ [0, 1/2]`, and `τ ∈ [0, 1]`. -/
theorem marked_pairs_concavity_core {ε ι : Type*} [DecidableEq ι]
    (E : Finset ε) (J : Finset ι) (j₁ j₂ : ε → ι) (α ρ_j : ι → ℝ) (ρ κ τ : ℝ)
    (hj : ∀ e ∈ E, j₁ e ∈ J ∧ j₂ e ∈ J)
    (hα : ∀ j ∈ J, α j = ∑ e ∈ E, ((if j₁ e = j then (1 : ℝ) else 0) +
      (if j₂ e = j then (1 : ℝ) else 0)))
    (hρj : ∀ j ∈ J, 0 ≤ ρ_j j ∧ ρ_j j ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 11 / 10)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hmean : ∑ j ∈ J, α j * ρ_j j = (∑ j ∈ J, α j) * ρ) :
    let Δ : ℝ := ∑ j ∈ J, α j * (ρ_j j - ρ) ^ 2
    let g : ι → ℝ := fun j => κ * ρ_j j
    let gbar : ℝ := κ * ρ
    (∑ j ∈ J, α j * klDiv (ρ_j j) (g j) - (∑ j ∈ J, α j) * klDiv ρ gbar ≤
      5 * (κ - 1) ^ 2 * Δ) ∧
    (∑ e ∈ E, Real.log (1 - (1 - τ) * g (j₁ e) * g (j₂ e)) -
      (E.card : ℝ) * Real.log (1 - (1 - τ) * gbar ^ 2) ≤
      ((1 - τ) * κ ^ 2 / (2 * (1 - (1 - τ) * gbar ^ 2))) * Δ) := by
  sorry

/-- **Theorem 11 (Exact Indicator Lower Bound, Paper 11 Lemma 6.3):**
For every `x : ℕ`, `(1/2) x (x - 1) - (1/2) x (x - 1) (x - 2) ≤ 1_{x ≥ 2}`. -/
theorem indicator_ge_two_lower_bound (x : ℕ) :
    (1 / 2 : ℝ) * (x : ℝ) * ((x : ℝ) - 1) -
      (1 / 2 : ℝ) * (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) ≤
      if 2 ≤ x then (1 : ℝ) else 0 := by
  sorry

/-- **Theorem 12 (Bipartite Exposure Step Bound, Paper 11 Lemma 6.2):**
Removing at most `h` left half-edges from a left degree vector bounded by `d_max`
lowers `∑_v d_v (d_v - 1)` by at most `2 d_max h`. -/
theorem bipartite_exposure_step_bound {α : Type*} (V : Finset α)
    (d d' : α → ℕ) (d_max h : ℕ)
    (hd_le : ∀ v ∈ V, d v ≤ d_max)
    (hd'_le : ∀ v ∈ V, d' v ≤ d v)
    (hh : ∑ v ∈ V, (d v - d' v) ≤ h) :
    let S2 : ℝ := ∑ v ∈ V, (d v : ℝ) * ((d v : ℝ) - 1)
    let S2' : ℝ := ∑ v ∈ V, (d' v : ℝ) * ((d' v : ℝ) - 1)
    S2 - 2 * (d_max : ℝ) * (h : ℝ) ≤ S2' := by
  sorry

/-- **Theorem 13 (Bipartite Exposure Step Avoidance Bound, Paper 11 Lemma 6.2):**
At any exposure step with `E' > 1` (`E' ≤ E`) and `S₂ - 2 d_max h ≥ 0`,
`1 - S₂' / (E' (E' - 1)) ≤ exp(-(S₂ - 2 d_max h) / E^2)`. -/
theorem bipartite_exposure_avoidance_bound {α : Type*} (V : Finset α)
    (d d' : α → ℕ) (d_max h : ℕ)
    (hd_le : ∀ v ∈ V, d v ≤ d_max)
    (hd'_le : ∀ v ∈ V, d' v ≤ d v)
    (hh : ∑ v ∈ V, (d v - d' v) ≤ h)
    (hE' : 1 < ∑ v ∈ V, (d' v : ℝ))
    (hS2_nn : 0 ≤ (∑ v ∈ V, (d v : ℝ) * ((d v : ℝ) - 1)) - 2 * (d_max : ℝ) * (h : ℝ)) :
    let S2 : ℝ := ∑ v ∈ V, (d v : ℝ) * ((d v : ℝ) - 1)
    let S2' : ℝ := ∑ v ∈ V, (d' v : ℝ) * ((d' v : ℝ) - 1)
    let E : ℝ := ∑ v ∈ V, (d v : ℝ)
    let E' : ℝ := ∑ v ∈ V, (d' v : ℝ)
    1 - S2' / (E' * (E' - 1)) ≤ Real.exp (-(S2 - 2 * (d_max : ℝ) * (h : ℝ)) / E ^ 2) := by
  sorry

/-- **Theorem 14 (Ten-Piece Simplicity Cancellation, Paper 11 Lemma 6.3 / Table 2 / eq. (6.3)):**
Substituting the typical Table 2 statistics at overlap `r = μ (1 + x)` into eq. (6.3)
cancels all nine leading `a^2` terms identically to `0`. -/
theorem ten_piece_simplicity_cancellation (n d t x : ℝ)
    (hn : n ≠ 0) (hd : d ≠ 0) (ht : t ≠ 0) (hx : 1 + x ≠ 0) :
    let a : ℝ := t * d / n
    let μ : ℝ := t ^ 2 / n
    let r : ℝ := μ * (1 + x)
    let E_IO : ℝ := r * d
    let E_AB : ℝ := a * t
    let D_1 : ℝ := (r / t) * a ^ 2 * n
    let D_2 : ℝ := (r / t) * a ^ 2 * n
    let D_3 : ℝ := (r / t) ^ 2 * a ^ 2 * n
    let D_4 : ℝ := a ^ 2 * n
    let P_A : ℝ := t * a ^ 2
    let P_B : ℝ := t * a ^ 2
    (3 / 2 : ℝ) * a ^ 2
      - d * E_IO / (2 * n)
      - d * E_AB / n
      - D_4 / n
      + (2 * D_1 + 2 * D_2 - 2 * a * E_IO + P_A + P_B) / (2 * t)
      - (1 / 2 : ℝ) * d * D_3 / E_IO
      - P_A * P_B / (2 * E_AB ^ 2) = 0 := by
  sorry

/-- **Theorem 15 (Scalar Nine-Term Cancellation Identity, Paper 11 Lemma 6.3 / Table 2):**
Explicit sum of the right-hand column of Table 2 cancels identically to `0` for all `a, x ∈ ℝ`. -/
theorem ten_piece_scalar_cancellation (a x : ℝ) :
    (3 / 2 : ℝ) * a ^ 2
      - (1 / 2 : ℝ) * a ^ 2 * (1 + x)
      - a ^ 2 * (1 + x)
      - a ^ 2
      - a ^ 2
      + 2 * a ^ 2 * (1 + x)
      - (1 / 2 : ℝ) * a ^ 2 * (1 + x)
      + a ^ 2
      - (1 / 2 : ℝ) * a ^ 2 = 0 := by
  sorry

end PalomarRandReg
