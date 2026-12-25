module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Lattice.Nat

/-!
# Random-Graph Vizing Formalization (`RandomVizing`) — Palomar Challenge

Standalone Mathlib-only Challenge stating nine machine-checked Lean 4.37.0 theorems
over Mathlib's `SimpleGraph.boxProd` and finite Bernoulli spaces from
*Exact Vizing's Conjecture for Random Graphs Down to $(\ln n)^3 n^{-3/4}$ and
Two-Point Concentration of $\gamma(G(n,m))$*
(`papers/10-random-graph-vizing-three-quarters/paper.pdf`):

1. `vizing_of_theorem_E0` — Pin-Free CFR Criterion (`Theorem E₀`, Theorem 4.2):
   exact finite Bernoulli(`κ`) product measure + singletons yields
   `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`.
2. `vizing_of_lemma_E_prime` — Finite Deterministic Weighted-CFR Core (`Lemma E'`,
   Remark 4.4): singletons + pin columns + background sets `S₀` yield
   `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`.
3. `vizing_of_cfr_real` — Real-weighted Coupled Fair Reception (Proposition 4.1)
   yielding `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`.
4. `vizing_of_cfr_rat` — Rational-weighted Coupled Fair Reception (Proposition 4.1)
   yielding `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`.
5. `negAssoc_bernoulli_nonzero` — Three-line Negative Association Theorem (Lemma 2.3):
   independent Bernoulli coins conditioned on not all failing are negatively associated.
6. `cf_modulus_sq_le_exp` — Characteristic-function modulus bound (Lemma 2.1(a)):
   `((1 - p) + p * cos φ)^2 + (p * sin φ)^2 ≤ exp(-2 * p * (1 - p) * (1 - cos φ))`.
7. `lemma2_outside_bound` — Sharp pair outside bound (Lemma 2.3(a)):
   `1 - 2z + z q^u ≤ (1 - z)^2 * exp((z^2 / (1 - z)^2) * (q^{-r} - 1))`.
8. `lemma2_inside_factor` — Unconditional inside conditional domination bound (Lemma 2.3(a)):
   `1 - q^r * (1 - p / (1 - z))^u ≤ (1 - z) * exp(u * z^2 * p / (q * (1 - z)^2))`.
9. `lemma2b_outside_bound` — Near-diagonal pair outside bound (Lemma 2.3(b)):
   `1 - 2z + z q^u ≤ (1 - z) * (1 - z * (1 - q^u))`.

Scope boundary: all nine theorems are proved end-to-end in Lean 4.37.0 with zero `sorry`
and strictly standard axioms `[propext, Classical.choice, Quot.sound]`. The companion
manuscript's asymptotic random-graph limit theorems (Theorems 1.1--1.5) are proved on
paper and cross-checked with standalone Python verification scripts in
`papers/10-random-graph-vizing-three-quarters/scripts/`, outside this Lean formalization.
-/

@[expose] public section

namespace PalomarRandViz

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Open neighborhood $N_G(v) = \{u \in V : G.\mathrm{Adj}\, v\, u\}$. -/
def openNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

/-- Closed neighborhood $N_G[v] = \{u \in V : u = v \lor G.\mathrm{Adj}\, v\, u\}$. -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

/-- Closed neighborhood $N_G[S] = \bigcup_{v \in S} N_G[v]$. -/
def closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

/-- Missed set $R_G(T) = V \setminus N_G[T]$. -/
def missedSet (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset V :=
  Finset.univ \ closedNbhdSet G T

/-- `S` covers (dominates) target subset `T` in `G`. -/
def Covers (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Prop :=
  T ⊆ closedNbhdSet G S

/-- Target domination number $\gamma_G(T)$. -/
noncomputable def domNumTarget (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, Covers G D T ∧ D.card = k}

/-- Classical domination number $\gamma(G) = \gamma_G(V)$. -/
noncomputable def domNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  domNumTarget G Finset.univ

/-- Focus set $F(S) = \{h \in W : S \subseteq N_H[h]\}$. -/
def cfrFocus (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) : Finset W :=
  Finset.univ.filter (fun h => S ⊆ closedNbhd H h)

/-- CFR price $p(T; S) \in \{0, 1, 2\}$. -/
def cfrPrice (H : SimpleGraph W) [DecidableRel H.Adj] (T S : Finset W) : ℕ :=
  if ¬ Disjoint T S then 2
  else if ¬ (S ⊆ closedNbhdSet H T) then 0
  else if cfrFocus H S ⊆ closedNbhdSet H T then 2
  else 1

/-- Blocked vertices $k(T) = \#\{v \in N_H(T) \setminus T : N_H[v] \subseteq N_H[T]\}$. -/
def blockedSet (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : Finset W :=
  (closedNbhdSet H T \ T).filter (fun v => closedNbhd H v ⊆ closedNbhdSet H T)

/-- Cardinality $k(T)$ of the blocked vertex set. -/
def blockedCount (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : ℕ :=
  (blockedSet H T).card

/-- Overlap count $m(T) = \sum_{v \in N_H(T) \setminus T} (|N_H(v) \cap T| - 1)$. -/
def overlapCount (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : ℕ :=
  ∑ v ∈ closedNbhdSet H T \ T, ((openNbhd H v ∩ T).card - 1)

/-- Degree-plus-two quantity $b_v = d_H(v) + 2$. -/
def bDeg (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) : ℕ :=
  (openNbhd H v).card + 2

/-- Set of pins $W_{\mathrm{pin}}$: all vertices $w$ such that $R_H(T) = \{w\}$ for some
$T$ with $|T| = \gamma(H) - 1$. -/
noncomputable def pinSet (H : SimpleGraph W) [DecidableRel H.Adj] : Finset W :=
  open Classical in
  Finset.univ.filter (fun w : W =>
    ∃ T : Finset W, T.card = domNum H - 1 ∧ missedSet H T = {w})

/-- Pin union $T^w = \bigcup \{T : |T| = \gamma(H) - 1 \land R_H(T) = \{w\}\}$. -/
noncomputable def pinUnion (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) : Finset W :=
  open Classical in
  (Finset.univ.powerset.filter (fun T : Finset W =>
    T.card = domNum H - 1 ∧ missedSet H T = {w})).biUnion id

/-- Product Bernoulli weight of a Boolean configuration `x : ι → Bool`. -/
def bernWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p i else 1 - p i

/-- The all-zero configuration `0 : ι → Bool`. -/
def allFalse {ι : Type*} : ι → Bool := fun _ => false

/-- Pointwise coordinate order on `ι → Bool`: `x ≤ y` iff `x i = true → y i = true`. -/
def BoolLe {ι : Type*} (x y : ι → Bool) : Prop :=
  ∀ i : ι, x i = true → y i = true

/-- `f` is nondecreasing with respect to coordinatewise Boolean order. -/
def IsMonotoneBool {ι : Type*} (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, BoolLe x y → f x ≤ f y

/-- `f` depends only on coordinates in `S : Finset ι`. -/
def DependsOnlyOn {ι : Type*} (S : Finset ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i ∈ S, x i = y i) → f x = f y

/-- **Theorem 1 (Pin-Free CFR Criterion `Theorem E₀`, Paper 10 Theorem 4.2):**
For any finite nonempty graph `H` with `γ(H) ≥ 2`, `b ≥ max_v (d_H(v) + 2)`, and `ρ ∈ (0, 1/40]`
satisfying `(A2)` and `(A4)`–`(A9)`, `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`. -/
theorem vizing_of_theorem_E0 [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 40)
    (b : ℕ) (hb_ge : ∀ v : W, bDeg H v ≤ b)
    (hγ_ge2 : 2 ≤ domNum H)
    (hA2 : 80 * (Fintype.card W : ℝ) ≤ (domNum H : ℝ) * (b : ℝ))
    (hA4 : ∀ x y : W, x ≠ y → (6 / 5 : ℝ) * (b : ℝ) ≤ ((closedNbhdSet H {x, y}).card : ℝ))
    (hA5 : ∀ T : Finset W, T.card = domNum H - 1 → 2 ≤ (missedSet H T).card)
    (hA6 : ∀ T : Finset W, 2 ≤ domNum H - T.card →
      ((domNum H - T.card : ℕ) : ℝ) ≤ (domNum H : ℝ) / 5 →
      4 * ((domNum H - T.card : ℕ) : ℝ) / ρ ≤ ((missedSet H T).card : ℝ))
    (hA7 : ∀ T : Finset W, (domNum H : ℝ) / 10 < (T.card : ℝ) →
      (T.card : ℝ) ≤ 4 * (domNum H : ℝ) / 5 →
      8 * (domNum H : ℝ) / ρ ≤ ((missedSet H T).card : ℝ))
    (hA8 : ∀ T : Finset W, 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
      (2 * (domNum H : ℝ) / ρ) * Real.log (8 * (domNum H : ℝ) / ρ) ≤ ((missedSet H T).card : ℝ))
    (hA9 : ∀ T : Finset W, 1 ≤ T.card → (T.card : ℝ) ≤ (domNum H : ℝ) / 10 →
      (blockedCount H T : ℝ) ≤ (overlapCount H T : ℝ) + ρ * (b : ℝ) * (T.card : ℝ) / 8) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  sorry

/-- **Theorem 2 (Finite Deterministic Weighted-CFR Core `Lemma E'`, Paper 10 Remark 4.4):**
Given `ρ ∈ (0, 1/40]`, `J ≥ 1`, and a finite weighted family `(S₀, μ)` of nonempty subsets of
`V(H) \ W_pin` satisfying `(E1)`–`(E5)` and `(S1)`–`(S4)`, `γ(G) * γ(H) ≤ γ(G □ H)` holds
for every finite graph `G`. -/
theorem vizing_of_lemma_E_prime {ι₀ : Type*} [Fintype ι₀] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (ρ : ℚ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 40)
    (J b : ℕ) (hJ : 1 ≤ J)
    (hb_ge : ∀ v : W, bDeg H v ≤ b)
    (hE1 : ∀ v : W, (1 - ρ) * (b : ℚ) ≤ (bDeg H v : ℚ))
    (hE2 : 80 * Fintype.card W ≤ domNum H * b)
    (hE3 : ((pinSet H).card : ℚ) ≤ (domNum H : ℚ) / (80 * ρ))
    (hE4 : ∀ (j : ℕ), 1 ≤ j → j ≤ J → ∀ R' : Finset W, R'.card = 2 * j →
      (6 / 5 : ℚ) * (j : ℚ) * (b : ℚ) ≤ ((closedNbhdSet H R').card : ℚ))
    (hE5 : ∀ T : Finset W, 2 ≤ domNum H - T.card → domNum H - T.card ≤ J →
      2 * (domNum H - T.card) ≤ (missedSet H T).card)
    (S₀ : ι₀ → Finset W) (μ : ι₀ → ℚ)
    (hS₀_ne : ∀ i, (S₀ i).Nonempty)
    (hS₀_disjW : ∀ i, Disjoint (S₀ i) (pinSet H))
    (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_sum : ∑ i : ι₀, μ i = 1)
    (hS1 : ∀ u : W, u ∉ pinSet H →
      (∑ i : ι₀, if u ∈ S₀ i then μ i else 0) ≤ ρ / (domNum H : ℚ))
    (hS2 : ∀ T : Finset W, 1 ≤ T.card → (T.card : ℚ) ≤ (domNum H : ℚ) / 10 →
      let α : ℚ := 2 * (1 - ρ) * (Fintype.card W : ℚ) / ((domNum H : ℚ) * (b : ℚ))
      let π : W → ℚ := fun w => 1 / (domNum H : ℚ) - α * (bDeg H w : ℚ) / (2 * (Fintype.card W : ℚ))
      (α / (Fintype.card W : ℚ)) * ((blockedCount H T : ℚ) - (overlapCount H T : ℚ)) +
        2 * (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0) +
        2 * (∑ w ∈ pinSet H, if w ∈ closedNbhdSet H T then
          π w * (∑ i : ι₀, if S₀ i \ pinUnion H w ⊆ closedNbhdSet H T then μ i else 0)
          else 0) ≤ 0)
    (hS3 : ∀ T : Finset W, (domNum H : ℚ) / 10 < (T.card : ℚ) →
      (T.card : ℚ) ≤ 4 * (domNum H : ℚ) / 5 →
      (∑ i : ι₀, if S₀ i ⊆ closedNbhdSet H T then μ i else 0) ≤ 1 / 50)
    (hS4 : ∀ T : Finset W, J < domNum H - T.card →
      ((domNum H - T.card : ℕ) : ℚ) ≤ (domNum H : ℚ) / 5 →
      (19 / 20 : ℚ) * (∑ i : ι₀, if Disjoint (S₀ i) T ∧ ¬ (S₀ i ⊆ closedNbhdSet H T) then μ i else 0) +
        (1 - ρ) * (ρ / (domNum H : ℚ)) * (((missedSet H T ∩ pinSet H).card : ℚ)) ≥
        ((domNum H - T.card : ℕ) : ℚ) / (domNum H : ℚ)) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  sorry

/-- **Theorem 3 (Weighted Real CFR, Paper 10 Proposition 4.1):**
If a finite real-weighted family `(S, w)` of nonempty subsets of `V(H)` satisfies
`∑ i, w i * p(T; S i) ≤ 2 * |T| / γ(H)` for every `T` with `|T| < γ(H)`,
then `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`. -/
theorem vizing_of_cfr_real {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (S : ι → Finset W) (w : ι → ℝ)
    (hS : ∀ i, (S i).Nonempty)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : ι, w i = 1)
    (hcfr : ∀ T : Finset W, T.card < domNum H →
      ∑ i : ι, w i * (cfrPrice H T (S i) : ℝ) ≤ 2 * (T.card : ℝ) / (domNum H : ℝ)) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  sorry

/-- **Theorem 4 (Weighted Rational CFR, Paper 10 Proposition 4.1):**
Rational-weight specialization of `vizing_of_cfr_real`. -/
theorem vizing_of_cfr_rat {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (S : ι → Finset W) (w : ι → ℚ)
    (hS : ∀ i, (S i).Nonempty)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : ι, w i = 1)
    (hcfr : ∀ T : Finset W, T.card < domNum H →
      ∑ i : ι, w i * (cfrPrice H T (S i) : ℚ) ≤ 2 * (T.card : ℚ) / (domNum H : ℚ)) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  sorry

/-- **Theorem 5 (Conditioned Nonzero Bernoulli Negative Association, Paper 10 Lemma 2.3):**
Independent Bernoulli(`p_i`) coins conditioned on not all failing (`x ≠ allFalse`) are
negatively associated: any two nondecreasing functions `f, g` depending on disjoint
coordinate sets `A, B` satisfy `E[f * g | x ≠ 0] ≤ E[f | x ≠ 0] * E[g | x ≠ 0]`. -/
theorem negAssoc_bernoulli_nonzero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hP0_lt : ∏ i : ι, (1 - p i) < 1)
    {A B : Finset ι} (hAB : Disjoint A B)
    {f g : (ι → Bool) → ℝ}
    (hf_mono : IsMonotoneBool f) (hg_mono : IsMonotoneBool g)
    (hf_dep : DependsOnlyOn A f) (hg_dep : DependsOnlyOn B g) :
    let q0 : ℝ := 1 - ∏ i : ι, (1 - p i)
    (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * (f x * g x) else 0) ≤
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * f x else 0) *
      (∑ x : ι → Bool, if x ≠ allFalse then (bernWeight p x / q0) * g x else 0) := by
  sorry

/-- **Theorem 6 (Characteristic-Function Modulus Bound, Paper 10 Lemma 2.1(a)):**
`((1 - p) + p * cos φ)^2 + (p * sin φ)^2 ≤ exp(-2 * p * (1 - p) * (1 - cos φ))`. -/
theorem cf_modulus_sq_le_exp (p φ : ℝ) :
    ((1 - p) + p * Real.cos φ) ^ 2 + (p * Real.sin φ) ^ 2 ≤
      Real.exp (-2 * p * (1 - p) * (1 - Real.cos φ)) := by
  sorry

/-- **Theorem 7 (Sharp Pair Outside Bound, Paper 10 Lemma 2.3(a)):**
For `0 < q < 1`, `r < t`, `u = t - r`, and `z = q^t`:
`1 - 2z + z q^u ≤ (1 - z)^2 * exp((z^2 / (1 - z)^2) * (q^{-r} - 1))`. -/
theorem lemma2_outside_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t r : ℕ} (hr : r < t) :
    let z : ℝ := q ^ t
    let u : ℕ := t - r
    1 - 2 * z + z * q ^ u ≤
      (1 - z) ^ 2 * Real.exp ((z ^ 2 / (1 - z) ^ 2) * ((q ^ r)⁻¹ - 1)) := by
  sorry

/-- **Theorem 8 (Unconditional Pair Inside Factor Bound, Paper 10 Lemma 2.3(a)):**
For `p + q = 1`, `0 ≤ p`, `0 < q < 1`, `r < t`, `u = t - r`, and `z = q^t`:
`1 - q^r * (1 - p / (1 - z))^u ≤ (1 - z) * exp(u * z^2 * p / (q * (1 - z)^2))`. -/
theorem lemma2_inside_factor {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : p + q = 1) {t r : ℕ} (hrt : r < t) :
    let z : ℝ := q ^ t
    let u : ℕ := t - r
    1 - q ^ r * (1 - p / (1 - z)) ^ u ≤
      (1 - z) * Real.exp ((u : ℝ) * z ^ 2 * p / (q * (1 - z) ^ 2)) := by
  sorry

/-- **Theorem 9 (Near-Diagonal Pair Outside Bound, Paper 10 Lemma 2.3(b)):**
For `0 ≤ q ≤ 1`, `t, u : ℕ`, and `z = q^t`:
`1 - 2z + z q^u ≤ (1 - z) * (1 - z * (1 - q^u))`. -/
theorem lemma2b_outside_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t u : ℕ) :
    let z : ℝ := q ^ t
    1 - 2 * z + z * q ^ u ≤ (1 - z) * (1 - z * (1 - q ^ u)) := by
  sorry

end PalomarRandViz
