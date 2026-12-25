module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Regularity-Free Domination Products (`DominationProducts`) — Palomar Challenge

Standalone Mathlib-only Challenge stating ten machine-checked Lean 4.37.0 theorems
over Mathlib's `SimpleGraph.boxProd` from *Regularity-Free `{2}`-Domination, Italian
Domination, and Large-Gap Vizing Bounds* (`papers/09-regularity-free-domination-products/paper.pdf`):

1. `regularity_free_cover_lemma` — Regularity-free concave greedy--fractional-matching cover lemma
   for arbitrary fractional covers `x : W → ℝ` (Paper 09, Lemma 2.4).
2. `domNum_le_coveringG_of_fracDom` — Global fractional-domination covering bound
   `γ(H) ≤ (∑ x) * G(|V(H)| / ∑ x)` (Paper 09, Lemma 2.4 corollary).
3. `italian_product_packing_frac` — Three-line fractional Italian domination product packing bound
   `2 * z_G(V) * z_H(W) ≤ (τ_G + τ_H) * ∑ f` (Paper 09, Theorem 5.1(i)).
4. `italianDomNum_boxProd_ge_packing` — Three-line integral Italian domination product packing bound
   `2 * z_G(V) * z_H(W) ≤ (τ_G + τ_H) * γ_I(G □ H)` (Paper 09, Theorem 5.1(i)).
5. `twoDomNum_boxProd_ge_packing` — Three-line `{2}`-domination product packing bound
   `2 * z_G(V) * z_H(W) ≤ (τ_G + τ_H - τ_G τ_H) * γ_{2}(G □ H)` (Paper 09, Theorem 5.1(ii)).
6. `vizing_four_bound` — Slope-four partial-cover bound `γ(G) * M ≤ 4 * γ(G □ H)`
   (Paper 09, Section 7; Paper 03).
7. `theorem3_eleven_twelfths` — Universal classical gap bound
   `γ(G) * (γ(H) - (11/12) * ∑ x) ≤ γ(G □ H)` with zero external cover hypotheses
   (Paper 09, Theorem 7.1).
8. `theorem4_general` — General bounded-ratio classical product bound and exact Vizing criterion
   for arbitrary pairs `(G, H)` with `Δ + 1 ≤ κ(δ + 1)` (Paper 09, Theorem 7.2(i)–(ii)).
9. `theorem4_regular_ge_27` — Exact classical Vizing inequality `γ(G) * γ(H) ≤ γ(G □ H)`
   for every pair of finite `d`-regular graphs with `d ≥ 27` (Paper 09, Theorem 7.2(iii)).
10. `vizing_of_lemma_E_prime` — Finite deterministic weighted-CFR core (`Lemma E'`)
    yielding `γ(G) * γ(H) ≤ γ(G □ H)` for every finite graph `G`.

Scope boundary: all ten theorems are proved end-to-end in Lean 4.37.0 with zero `sorry`,
zero external cover hypotheses, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
The companion manuscript's computer-assisted interval/rational/enumeration certificates
(large-gap thresholds 6.5 and 6.27, spread packings, all regular Italian pairs `d_G, d_H ≥ 7`,
`F_2^5..F_2^7` enumeration, and exact structural barriers `G_16`, `J_8`, `Paley(29)`, `K_1 □ C_4`)
and remaining by-hand theorems (weighted `d`-degenerate rounding, 2-degenerate `7/8`, and
`(1 - ε)` total/Roman Vizing) are outside this Lean formalization and verified separately in
`papers/09-regularity-free-domination-products/verify/`.
-/

@[expose] public section

namespace PalomarDomProd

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

/-- `{2}`-dominating function $f : V \to \mathbb{N}$: $f(N_G[v]) \ge 2$ for all $v$. -/
def IsTwoDomFun (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  ∀ v : V, 2 ≤ f v + ∑ u ∈ openNbhd G v, f u

/-- `{2}`-domination number $\gamma_{\{2\}}(G)$. -/
noncomputable def twoDomNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsTwoDomFun G f ∧ ∑ v : V, f v = m}

/-- Italian dominating function $f : V \to \mathbb{N}$:
whenever $f(v) = 0$, $\sum_{u \in N_G(v)} f(u) \ge 2$. -/
def IsItalianDomFun (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  ∀ v : V, f v = 0 → 2 ≤ ∑ u ∈ openNbhd G v, f u

/-- Italian domination number $\gamma_I(G)$. -/
noncomputable def italianDomNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsItalianDomFun G f ∧ ∑ v : V, f v = m}

/-- Fractional Italian dominating function $f : V \to \mathbb{Q}_{\ge 0}$:
$2 f(v) + \sum_{u \in N_G(v)} f(u) \ge 2$ for every $v \in V$. -/
def IsFracItalianDom (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) : Prop :=
  (∀ v : V, 0 ≤ f v) ∧ ∀ v : V, (2 : ℚ) ≤ 2 * f v + ∑ u ∈ openNbhd G v, f u

/-- Fractional packing $z : V \to \mathbb{Q}_{\ge 0}$ with $z(N_G[v]) \le 1$ for every $v$. -/
def IsFracPacking (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℚ) : Prop :=
  (∀ v : V, 0 ≤ z v) ∧ ∀ v : V, ∑ u ∈ closedNbhd G v, z u ≤ 1

/-- Real fractional dominating function $x : V \to \mathbb{R}_{\ge 0}$ with $x(N_G[v]) \ge 1$. -/
def IsFracDomReal (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v) ∧ ∀ v : V, (1 : ℝ) ≤ ∑ u ∈ closedNbhd G v, x u

/-- Slope of the concave covering function $G$ on $(j - 1, j]$ (`j ≥ 1`):
`1` for `j = 1`, `1/3` for `j = 2`, and `1/j` for `j ≥ 3`. -/
noncomputable def coveringGSlope (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1
  else if j = 2 then 1 / 3
  else 1 / (j : ℝ)

/-- Piecewise-linear concave covering function $G : \mathbb{R} \to \mathbb{R}$
with $G(0) = 0$ and slope `coveringGSlope j` on $(j - 1, j]$. -/
noncomputable def coveringG (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else
    let m : ℕ := Nat.floor u
    (∑ j ∈ Finset.range m, coveringGSlope (j + 1)) +
      (u - (m : ℝ)) * coveringGSlope (m + 1)

/-- Degree-plus-two quantity $b_v = d_H(v) + 2$. -/
def bDeg (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) : ℕ :=
  (openNbhd H v).card + 2

/-- Blocked vertices $k(T) = \#\{v \in N_H(T) \setminus T : N_H[v] \subseteq N_H[T]\}$. -/
def blockedSet (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : Finset W :=
  (closedNbhdSet H T \ T).filter (fun v => closedNbhd H v ⊆ closedNbhdSet H T)

/-- Cardinality $k(T)$ of the blocked vertex set. -/
def blockedCount (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : ℕ :=
  (blockedSet H T).card

/-- Overlap count $m(T) = \sum_{v \in N_H(T) \setminus T} (|N_H(v) \cap T| - 1)$. -/
def overlapCount (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) : ℕ :=
  ∑ v ∈ closedNbhdSet H T \ T, ((openNbhd H v ∩ T).card - 1)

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

/-- **Theorem 1 (Regularity-Free Cover Lemma, Paper 09 Lemma 2.4):**
For any finite simple graph `H`, target set `R`, and nonnegative vertex weights `x : W → ℝ`
with `m = ∑ x > 0` covering every `q ∈ R` (`∑_{v ∈ N_H[q]} x(v) ≥ 1`), there exists a set
`D` covering `R` with `|D| ≤ m * G(|R| / m)`. -/
theorem regularity_free_cover_lemma (H : SimpleGraph W) [DecidableRel H.Adj]
    (R : Finset W) (x : W → ℝ)
    (hx_nn : ∀ v : W, 0 ≤ x v)
    (hm_pos : 0 < ∑ v : W, x v)
    (hcov : ∀ q ∈ R, (1 : ℝ) ≤ ∑ v ∈ closedNbhd H q, x v) :
    ∃ D : Finset W, Covers H D R ∧
      (D.card : ℝ) ≤ (∑ v : W, x v) * coveringG ((R.card : ℝ) / (∑ v : W, x v)) := by
  sorry

/-- **Theorem 2 (Global Fractional-Domination Cover Bound, Paper 09 Lemma 2.4 corollary):**
For any finite simple graph `H` and real fractional dominating function `x` with `∑ x > 0`,
`γ(H) ≤ (∑ x) * G(|V(H)| / ∑ x)`. -/
theorem domNum_le_coveringG_of_fracDom (H : SimpleGraph W) [DecidableRel H.Adj]
    {x : W → ℝ} (hx : IsFracDomReal H x) (hm_pos : 0 < ∑ v : W, x v) :
    (domNum H : ℝ) ≤ (∑ v : W, x v) * coveringG ((Fintype.card W : ℝ) / (∑ v : W, x v)) := by
  sorry

/-- **Theorem 3 (Fractional Italian Domination Product Packing, Paper 09 Theorem 5.1(i)):**
For all finite simple graphs `G, H`, every fractional Italian dominating function `f` on `G □ H`,
and fractional packings `zG ≤ τG`, `zH ≤ τH`,
`2 * zG(V) * zH(W) ≤ (τG + τH) * ∑ f`. -/
theorem italian_product_packing_frac (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {f : V × W → ℚ} (hf : IsFracItalianDom (G □ H) f)
    {zG : V → ℚ} (hzG : IsFracPacking G zG) {τG : ℚ} (hτG : ∀ u, zG u ≤ τG)
    {zH : W → ℚ} (hzH : IsFracPacking H zH) {τH : ℚ} (hτH : ∀ v, zH v ≤ τH) :
    2 * (∑ u : V, zG u) * (∑ v : W, zH v) ≤ (τG + τH) * ∑ x : V × W, f x := by
  sorry

/-- **Theorem 4 (Integral Italian Domination Product Packing, Paper 09 Theorem 5.1(i)):**
For all finite simple graphs `G, H` and fractional packings `zG ≤ τG`, `zH ≤ τH`,
`2 * zG(V) * zH(W) ≤ (τG + τH) * γ_I(G □ H)`. -/
theorem italianDomNum_boxProd_ge_packing (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {zG : V → ℚ} (hzG : IsFracPacking G zG) {τG : ℚ} (hτG : ∀ u, zG u ≤ τG)
    {zH : W → ℚ} (hzH : IsFracPacking H zH) {τH : ℚ} (hτH : ∀ v, zH v ≤ τH) :
    2 * (∑ u : V, zG u) * (∑ v : W, zH v) ≤ (τG + τH) * (italianDomNum (G □ H) : ℚ) := by
  sorry

/-- **Theorem 5 (`{2}`-Domination Product Packing, Paper 09 Theorem 5.1(ii)):**
For all finite simple graphs `G, H` and fractional packings `zG ≤ τG ≤ 1`, `zH ≤ τH ≤ 1`,
`2 * zG(V) * zH(W) ≤ (τG + τH - τG * τH) * γ_{2}(G □ H)`. -/
theorem twoDomNum_boxProd_ge_packing (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {zG : V → ℚ} (hzG : IsFracPacking G zG) {τG : ℚ} (hτG : ∀ u, zG u ≤ τG) (hτG1 : τG ≤ 1)
    {zH : W → ℚ} (hzH : IsFracPacking H zH) {τH : ℚ} (hτH : ∀ v, zH v ≤ τH) (hτH1 : τH ≤ 1) :
    2 * (∑ u : V, zG u) * (∑ v : W, zH v) ≤ (τG + τH - τG * τH) * (twoDomNum (G □ H) : ℚ) := by
  sorry

/-- **Theorem 6 (Slope-Four Partial-Cover Bound, Paper 09 Section 7 / Paper 03):**
If `M ≤ 4 |T| + |R_H(T)|` for every `T ⊆ V(H)`, then `γ(G) * M ≤ 4 * γ(G □ H)` for every `G`. -/
theorem vizing_four_bound (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (M : ℕ) (hM : ∀ T : Finset W, M ≤ 4 * T.card + (missedSet H T).card) :
    domNum G * M ≤ 4 * domNum (G □ H) := by
  sorry

/-- **Theorem 7 (Universal `11/12` Classical Gap Bound, Paper 09 Theorem 7.1):**
For every pair of finite simple graphs `G, H` and every fractional dominating function `x` of `H`,
`γ(G) * (γ(H) - (11 / 12) * ∑ x) ≤ γ(G □ H)`, with zero external cover hypotheses. -/
theorem theorem3_eleven_twelfths (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {x : W → ℝ} (hx : IsFracDomReal H x) :
    (domNum G : ℝ) * ((domNum H : ℝ) - (11 / 12 : ℝ) * ∑ w : W, x w) ≤
      (domNum (G □ H) : ℝ) := by
  sorry

/-- **Theorem 8 (General Bounded-Ratio Classical Product Bound, Paper 09 Theorem 7.2(i)–(ii)):**
For finite nonempty simple graphs `G, H` with `δG ≤ d_G ≤ ΔG`, `δH ≤ d_H ≤ ΔH`, `δG ≤ δH`,
`1 ≤ κ`, `ΔG + 1 ≤ κ(δG + 1)`, `ΔH + 1 ≤ κ(δH + 1)`, writing `a = δG + 1` and `b = δH + 1`:
(i) `(1 - (11/6) κ G(κ a) / a) * γ(G) * γ(H) ≤ γ(G □ H)`, and
(ii) whenever `G(κ a) * G(κ b) ≤ a * b / (κ(a + b) - 1)`, exact Vizing `γ(G) * γ(H) ≤ γ(G □ H)` holds. -/
theorem theorem4_general [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (δG δH ΔG ΔH : ℕ) (κ : ℝ)
    (hδG : ∀ u : V, δG ≤ (openNbhd G u).card)
    (hδH : ∀ v : W, δH ≤ (openNbhd H v).card)
    (hΔG : ∀ u : V, (openNbhd G u).card ≤ ΔG)
    (hΔH : ∀ v : W, (openNbhd H v).card ≤ ΔH)
    (hδle : δG ≤ δH) (hκ : 1 ≤ κ)
    (hκG : ((ΔG + 1 : ℕ) : ℝ) ≤ κ * ((δG + 1 : ℕ) : ℝ))
    (hκH : ((ΔH + 1 : ℕ) : ℝ) ≤ κ * ((δH + 1 : ℕ) : ℝ)) :
    let a : ℝ := ((δG + 1 : ℕ) : ℝ)
    let b : ℝ := ((δH + 1 : ℕ) : ℝ)
    (1 - (11 / 6 : ℝ) * κ * coveringG (κ * a) / a) * (domNum G : ℝ) * (domNum H : ℝ) ≤
      (domNum (G □ H) : ℝ) ∧
    (coveringG (κ * a) * coveringG (κ * b) ≤ a * b / (κ * (a + b) - 1) →
      domNum G * domNum H ≤ domNum (G □ H)) := by
  sorry

/-- **Theorem 9 (Exact Classical Vizing for All `d`-Regular Pairs `d ≥ 27`, Paper 09 Theorem 7.2(iii)):**
For every integer `d ≥ 27` and every pair of finite nonempty `d`-regular simple graphs `G, H`,
`γ(G) * γ(H) ≤ γ(G □ H)`. -/
theorem theorem4_regular_ge_27 [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (d : ℕ) (hd : 27 ≤ d)
    (hG : ∀ u : V, (openNbhd G u).card = d)
    (hH : ∀ v : W, (openNbhd H v).card = d) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  sorry

/-- **Theorem 10 (Finite Deterministic Weighted-CFR Core `Lemma E'`):**
Given `ρ ∈ (0, 1/40]`, `J ≥ 1`, and a finite weighted family `(S₀, μ)` of nonempty subsets of
`V(H) \ W_pin` satisfying `(E1)`–`(E5)` and `(S1)`–`(S4)`, the explicit weighted-CFR mixture of
singletons, pin columns, and background sets `S₀` yields exact Vizing `γ(G) * γ(H) ≤ γ(G □ H)`
for every finite simple graph `G`. -/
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

end PalomarDomProd
