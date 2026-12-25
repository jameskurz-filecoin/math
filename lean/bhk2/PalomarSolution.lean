module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Lattice.Nat
import BHK2

/-!
# Flagship BHK `k = 2` Formalization (`γ_{2}(G □ H) ≥ γ(G) γ(H)`) — Palomar Solution

Proves every declaration of `PalomarChallenge` from the `BHK2` library using pure explicit
proof terms, zero `sorry`, zero `_private` references, and only standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarBHK2

open Finset

variable {V W U ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype ι]

/-- Open neighborhood $N_G(v) = \{u \in V : G.\mathrm{Adj}\, v\, u\}$. -/
def openNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

/-- Closed neighborhood $N_G[v] = \{u \in V : u = v \lor G.\mathrm{Adj}\, v\, u\}$. -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

/-- Closed neighborhood $N_G[S] = \bigcup_{v \in S} N_G[v]$. -/
def closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

/-- `S` dominates (covers) target subset `T` in `G`. -/
def Covers (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Prop :=
  T ⊆ closedNbhdSet G S

/-- `D` is a dominating set of `G`. -/
def IsDomSet (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  Covers G D Finset.univ

/-- Target domination number $\gamma_G(T)$. -/
noncomputable def domNumTarget (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, Covers G D T ∧ D.card = k}

/-- Classical domination number $\gamma(G) = \gamma_G(V)$. -/
noncomputable def domNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  domNumTarget G Finset.univ

/-- `f : V → ℕ` is a `{2}`-dominating function of `G` if $f(N_G[v]) \ge 2$ everywhere. -/
def IsTwoDomFun (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  ∀ v : V, 2 ≤ f v + ∑ u ∈ openNbhd G v, f u

/-- `{2}`-domination number $\gamma_{\{2\}}(G)$. -/
noncomputable def twoDomNum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsTwoDomFun G f ∧ ∑ v : V, f v = m}

/-- Feasibility predicate for the Server-Client LP $\theta_T(H)$. -/
def IsThetaFeasible (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (y : W → ℝ) : Prop :=
  (∀ u, 0 ≤ y u) ∧
  (∀ u, u ∉ T → y u = 0) ∧
  (∀ u, y u + (1 / 4 : ℝ) * ∑ v ∈ openNbhd H u, y v ≤ 1) ∧
  (∀ u, y u + ∑ v ∈ openNbhd H u, y v ≤ 2)

/-- A capped row on `H` assigns a value in `{0, 1, 2}` to each vertex of `H`. -/
abbrev Row (W : Type*) := W → Fin 3

/-- Total weight $|t| = \sum_{u \in V(H)} t(u)$ of a row `t`. -/
def rowWeight (t : Row W) : ℕ :=
  ∑ u : W, (t u : ℕ)

/-- Columns with $t(h) = 0$ and $t(N_H(h)) \ge 2$. -/
def D2 (H : SimpleGraph W) [DecidableRel H.Adj] (t : Row W) : Finset W :=
  Finset.univ.filter (fun h => (t h : ℕ) = 0 ∧ 2 ≤ ∑ u ∈ openNbhd H h, (t u : ℕ))

/-- Deficit $\mathrm{def}_t(u) = \max(0, 2 - t(N_H[u]))$. -/
def defRow (H : SimpleGraph W) [DecidableRel H.Adj] (t : Row W) (u : W) : ℕ :=
  2 - ((t u : ℕ) + ∑ v ∈ openNbhd H u, (t v : ℕ))

/-- Row `c` hits column set `S` if $c(h) \ge 1$ for some $h \in S$. -/
def rowHits (c : Row W) (S : Finset W) : Prop :=
  ∃ h ∈ S, 0 < (c h : ℕ)

instance (c : Row W) (S : Finset W) : Decidable (rowHits c S) :=
  inferInstanceAs (Decidable (∃ h ∈ S, 0 < (c h : ℕ)))

/-- Server charge from a lonely row `t` to a neighbor row `c` on column set `S`. -/
noncomputable def sfr2ServerCharge (H : SimpleGraph W) [DecidableRel H.Adj]
    (σ : Row W → Finset W → W → ℝ) (c : Row W) (S : Finset W) (t : Row W) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u),
    σ t S u * min (1 : ℝ) ((c u : ℝ) / (defRow H t u : ℝ))

/-- Worst-case server charge over all rows `t` with $S \subseteq D_2(t)$, floored at `0`. -/
noncomputable def sfr2MaxServer (H : SimpleGraph W) [DecidableRel H.Adj]
    (σ : Row W → Finset W → W → ℝ) (c : Row W) (S : Finset W) : ℝ :=
  (Finset.univ.image (fun t : Row W =>
    if S ⊆ D2 H t then sfr2ServerCharge H σ c S t else 0) ∪ {0}).max' (by simp)

/-- Exact `SFR₂` cost of row `c` on column set `S`. -/
noncomputable def sfr2Cost (H : SimpleGraph W) [DecidableRel H.Adj]
    (o : Row W → Finset W → ℝ) (σ : Row W → Finset W → W → ℝ)
    (c : Row W) (S : Finset W) : ℝ :=
  if rowHits c S then 1
  else max (if S ⊆ D2 H c then (1 / 2 : ℝ) + (1 / 2 : ℝ) * o c S else 0)
           (sfr2MaxServer H σ c S)

/-- Total mass $\sum_{S \subseteq V(H)} \mu(S)$ of an `SFR₂` weighting `μ`. -/
def sfr2Mass (μ : Finset W → ℝ) : ℝ :=
  ∑ S : Finset W, μ S

/-- Feasibility predicate for a Set-Level Server Fair Reception (`SFR₂`) scheme. -/
def IsSFR2Feasible (H : SimpleGraph W) [DecidableRel H.Adj]
    (μ : Finset W → ℝ) (o : Row W → Finset W → ℝ)
    (σ : Row W → Finset W → W → ℝ) : Prop :=
  (∀ S, 0 ≤ μ S) ∧
  (μ ∅ = 0) ∧
  (∀ t S, 0 ≤ o t S) ∧
  (∀ t S u, 0 ≤ σ t S u) ∧
  (∀ t S, S.Nonempty → S ⊆ D2 H t →
    o t S + ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u), σ t S u = 1) ∧
  (∀ c : Row W, ∑ S : Finset W, μ S * sfr2Cost H o σ c S ≤ (rowWeight c : ℝ))

/-- Vertex set of the 1-subdivision $S(G_0)$. -/
abbrev SubdivVert (G₀ : SimpleGraph U) [DecidableRel G₀.Adj] :=
  U ⊕ { e : Sym2 U // e ∈ G₀.edgeFinset }

/-- The 1-subdivision $S(G_0)$ of a finite simple graph $G_0$. -/
def subdivision (G₀ : SimpleGraph U) [DecidableRel G₀.Adj] : SimpleGraph (SubdivVert G₀) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inr e => u ∈ e.val
    | Sum.inr e, Sum.inl u => u ∈ e.val
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

instance (G₀ : SimpleGraph U) [DecidableRel G₀.Adj] : DecidableRel (subdivision G₀).Adj :=
  fun x y => match x, y with
    | Sum.inl u, Sum.inr e => inferInstanceAs (Decidable (u ∈ e.val))
    | Sum.inr e, Sum.inl u => inferInstanceAs (Decidable (u ∈ e.val))
    | Sum.inl _, Sum.inl _ => Decidable.isFalse id
    | Sum.inr _, Sum.inr _ => Decidable.isFalse id

/-- Vertices of the reduced graph $K = H - R$. -/
abbrev OutsideVert (R : Finset W) := { v : W // v ∉ R }

/-- Induced subgraph $K = H - R$ on `OutsideVert R`. -/
def inducedMinus (H : SimpleGraph W) (R : Finset W) : SimpleGraph (OutsideVert R) :=
  H.induce { v : W | v ∉ R }

instance (H : SimpleGraph W) [DecidableRel H.Adj] (R : Finset W) :
    DecidableRel (inducedMinus H R).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj u.1 v.1))

/-- Probability $P_p = \Pr[p \in B]$. -/
def probChosen (prob : ι → ℝ) (B : ι → Finset W) (p : W) : ℝ :=
  ∑ i : ι, if p ∈ B i then prob i else 0

/-- Probability $Y_p = \Pr[p \notin B \land (B \cap R) \cap N_H(p) = \emptyset]$. -/
def probUnseen (H : SimpleGraph W) [DecidableRel H.Adj]
    (prob : ι → ℝ) (B : ι → Finset W) (R : Finset W) (p : W) : ℝ :=
  ∑ i : ι, if p ∉ B i ∧ Disjoint (B i ∩ R) (openNbhd H p) then prob i else 0

/-- The 4-cycle graph $C_4$ on `Fin 4`. -/
def cycle4 : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

instance : DecidableRel cycle4.Adj :=
  fun i j => inferInstanceAs (Decidable ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))

/-- A graph `H` has girth at least `5` (no 3-cycles and no 4-cycles). -/
def HasNo34Cycle (H : SimpleGraph W) : Prop :=
  (∀ a b c : W, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) ∧
  (∀ a b c d : W, a ≠ c → b ≠ d → ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a))

/-- Mode assigned to each outside neighbor `p ∈ Q` in `LP(μ)`:
`0` = Mode A, `1` = Mode C, `2` = Mode M. -/
abbrev AdaptMode := Fin 3

/-- Mode A: stand-in `(2/3, 2)` with `s_p * (-1/3, 1)`. -/
def AdaptMode.A : AdaptMode := 0

/-- Mode C: stand-in `(1, 1)` with `s_p * (1/3, -1)`. -/
def AdaptMode.C : AdaptMode := 1

/-- Mode M: stand-in `(1, 2)` with zero shift (covers both A and C). -/
def AdaptMode.M : AdaptMode := 2

/-- Mode vector `μ` covers binary choice `μ₀` on `Q`. -/
def AdaptMode.covers (μ : W → AdaptMode) (μ₀ : W → Bool) (Q : Finset W) : Prop :=
  ∀ p ∈ Q, μ p = AdaptMode.M ∨
    (μ₀ p = true ∧ μ p = AdaptMode.A) ∨
    (μ₀ p = false ∧ μ p = AdaptMode.C)

/-- Outside neighborhood $Q = N_H(R) \setminus R$. -/
def outsideNbhds (H : SimpleGraph W) [DecidableRel H.Adj] (R : Finset W) : Finset W :=
  (R.biUnion (openNbhd H)) \ R

/-- Outside vertex `p` is *open* for `B` if `p ∉ B` and `B ∩ R` misses `N_H(p)`. -/
def isOpenFor (H : SimpleGraph W) [DecidableRel H.Adj] (R B : Finset W) (p : W) : Prop :=
  p ∉ B ∧ Disjoint (B ∩ R) (openNbhd H p)

instance (H : SimpleGraph W) [DecidableRel H.Adj] (R B : Finset W) (p : W) :
    Decidable (isOpenFor H R B p) :=
  inferInstanceAs (Decidable (p ∉ B ∧ Disjoint (B ∩ R) (openNbhd H p)))

/-- Stand-in value for `y_p` in `LP(μ)`. -/
noncomputable def standinY (H : SimpleGraph W) [DecidableRel H.Adj]
    (R B : Finset W) (p : W) (m : AdaptMode) : ℝ :=
  if isOpenFor H R B p then
    if m = AdaptMode.A then 2 / 3 else 1
  else 0

/-- Stand-in value for `l_p = y(N_K[p])` in `LP(μ)`. -/
noncomputable def standinL (H : SimpleGraph W) [DecidableRel H.Adj]
    (R B : Finset W) (p : W) (m : AdaptMode) : ℝ :=
  if p ∈ B then 0
  else if isOpenFor H R B p then
    if m = AdaptMode.C then 1 else 2
  else 2

/-- Effective `Y_p` in `LP(μ)` after adding the mode-dependent `s_p` shift. -/
noncomputable def effY (H : SimpleGraph W) [DecidableRel H.Adj]
    (R : Finset W) (B : ι → Finset W) (μ : W → AdaptMode)
    (lam : ι → ℝ) (s : W → ℝ) (p : W) : ℝ :=
  (∑ i : ι, lam i * standinY H R (B i) p (μ p)) +
    if μ p = AdaptMode.A then -(1 / 3 : ℝ) * s p
    else if μ p = AdaptMode.C then (1 / 3 : ℝ) * s p
    else 0

/-- Effective `L_p` in `LP(μ)` after adding the mode-dependent `s_p` shift. -/
noncomputable def effL (H : SimpleGraph W) [DecidableRel H.Adj]
    (R : Finset W) (B : ι → Finset W) (μ : W → AdaptMode)
    (lam : ι → ℝ) (s : W → ℝ) (p : W) : ℝ :=
  (∑ i : ι, lam i * standinL H R (B i) p (μ p)) +
    if μ p = AdaptMode.A then s p
    else if μ p = AdaptMode.C then -s p
    else 0

/-- Feasibility predicate for `LP(μ)`. -/
def IsAdaptiveLPFeasible (H : SimpleGraph W) [DecidableRel H.Adj]
    (T R : Finset W) (B : ι → Finset W) (μ : W → AdaptMode)
    (lam : ι → ℝ) (z : W → ℝ) (s : W → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧
  (∑ i : ι, lam i = 1) ∧
  (∀ v, 0 ≤ z v) ∧
  (∀ v, v ∉ T ∩ R → z v = 0) ∧
  (∀ p, 0 ≤ s p) ∧
  (∀ p ∈ outsideNbhds H R,
    (∑ v ∈ openNbhd H p ∩ R, z v) + effL H R B μ lam s p ≤ 2) ∧
  (∀ p ∈ outsideNbhds H R,
    (3 / 4 : ℝ) * effY H R B μ lam s p +
      (1 / 4 : ℝ) * (effL H R B μ lam s p + ∑ v ∈ openNbhd H p ∩ R, z v) ≤ 1) ∧
  (∀ v ∈ R,
    z v + (∑ u ∈ openNbhd H v ∩ R, z u) +
      (∑ p ∈ openNbhd H v \ R, effY H R B μ lam s p) ≤ 2) ∧
  (∀ v ∈ R,
    z v + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v ∩ R, z u) +
      (∑ p ∈ openNbhd H v \ R, effY H R B μ lam s p)) ≤ 1) ∧
  (∑ i : ι, lam i * ((B i).card : ℝ) ≤ ∑ v ∈ R, z v)

/-- Slope of the concave covering function $G$ on $(j - 1, j]$. -/
noncomputable def coveringGSlope (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1
  else if j = 2 then 1 / 3
  else 1 / (j : ℝ)

/-- Harmonic number $H_m = \sum_{j=1}^m \frac{1}{j}$ as a real number. -/
noncomputable def harmonicReal (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

/-- Piecewise-linear concave covering function $G$. -/
noncomputable def coveringG (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else
    let m : ℕ := Nat.floor u
    (∑ j ∈ Finset.range m, coveringGSlope (j + 1)) +
      (u - (m : ℝ)) * coveringGSlope (m + 1)

/-! ### Headline Theorems (Pure Explicit Delegations to `BHK2`) -/

/-- **Theorem 1 (Column Server Potential Bound).** -/
theorem twoDom_boxProd_ge_theta (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {T : Finset W} {y : W → ℝ} (hy : IsThetaFeasible H T y) :
    (∑ v : W, y v) * (domNum G : ℝ) ≤ (twoDomNum (G □ H) : ℝ) :=
  BHK2.twoDom_boxProd_ge_theta G H ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2⟩

/-- **Theorem 2 (Set-Level Server Fair Reception).** -/
theorem twoDom_boxProd_ge_sfr2 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {μ : Finset W → ℝ} {o : Row W → Finset W → ℝ} {σ : Row W → Finset W → W → ℝ}
    (hfeas : IsSFR2Feasible H μ o σ) :
    sfr2Mass μ * (domNum G : ℝ) ≤ (twoDomNum (G □ H) : ℝ) :=
  BHK2.twoDom_boxProd_ge_sfr2 G H
    ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2⟩

/-- **Theorem 3a:** Uniform maximum-degree bound for $\Delta \ge 2$. -/
theorem twoDom_boxProd_ge_of_maxDeg_ge_two (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : ∀ u : W, (openNbhd H u).card ≤ Δ) :
    (2 * (Fintype.card W : ℝ) / ((Δ : ℝ) + 1)) * (domNum G : ℝ) ≤
      (twoDomNum (G □ H) : ℝ) :=
  BHK2.twoDom_boxProd_ge_of_maxDeg_ge_two G H hΔ hdeg

/-- **Theorem 3b:** Uniform maximum-degree bound for $\Delta \le 2$. -/
theorem twoDom_boxProd_ge_of_maxDeg_le_two (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {Δ : ℕ} (hΔ : Δ ≤ 2) (hdeg : ∀ u : W, (openNbhd H u).card ≤ Δ) :
    (4 * (Fintype.card W : ℝ) / ((Δ : ℝ) + 4)) * (domNum G : ℝ) ≤
      (twoDomNum (G □ H) : ℝ) :=
  BHK2.twoDom_boxProd_ge_of_maxDeg_le_two G H hΔ hdeg

/-- **Theorem 3c:** Regular-graph bound for $d \ge 2$. -/
theorem twoDom_boxProd_ge_of_regular (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {d : ℕ} (hd : 2 ≤ d) (hreg : ∀ u : W, (openNbhd H u).card = d) :
    (2 * (Fintype.card W : ℝ) / ((d : ℝ) + 1)) * (domNum G : ℝ) ≤
      (twoDomNum (G □ H) : ℝ) :=
  BHK2.twoDom_boxProd_ge_of_regular G H hd hreg

/-- **Theorem 3d:** Unconditional exact BHK `k = 2` for all cubic graphs `H`. -/
theorem bhk2_of_cubic (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hcubic : ∀ u : W, (openNbhd H u).card = 3) :
    domNum G * domNum H ≤ twoDomNum (G □ H) :=
  BHK2.bhk2_of_cubic G H hcubic

/-- **Theorem 3e:** Unconditional exact BHK `k = 2` for all 1-subdivisions $S(G_0)$. -/
theorem bhk2_of_subdivision (G : SimpleGraph V) (G₀ : SimpleGraph U)
    [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    [hdec : DecidableRel (G □ subdivision G₀).Adj] :
    domNum G * domNum (subdivision G₀) ≤ twoDomNum (G □ subdivision G₀) :=
  @BHK2.bhk2_of_subdivision _ _ _ _ _ _ G G₀ _ _ hdec

/-- **Theorem 4 (Target-Set Reduction Lemma):** Exact Reduction Lemma for $\theta_T(H) \ge \gamma_H(T)$. -/
theorem theta_reduction_lemma (H : SimpleGraph W) [DecidableRel H.Adj]
    (T R : Finset W)
    (hK : ∀ S : Finset (OutsideVert R),
      ∃ yS : OutsideVert R → ℝ,
        IsThetaFeasible (inducedMinus H R) S yS ∧
        (domNumTarget (inducedMinus H R) S : ℝ) ≤ ∑ u : OutsideVert R, yS u)
    (prob : ι → ℝ) (hprob_nn : ∀ i, 0 ≤ prob i) (hprob_sum : ∑ i : ι, prob i = 1)
    (B : ι → Finset W) (hB_cov : ∀ i : ι, Covers H (B i) (T ∩ R))
    (z : W → ℝ) (hz_nn : ∀ v, 0 ≤ z v) (hz_supp : ∀ v, v ∉ T ∩ R → z v = 0)
    (h1 : ∀ p : W, p ∉ R →
      ∑ v ∈ openNbhd H p ∩ R, z v ≤ 2 * probChosen prob B p)
    (h2 : ∀ v ∈ R,
      z v + (∑ u ∈ openNbhd H v ∩ R, z u) +
        (∑ p ∈ openNbhd H v \ R, probUnseen H prob B R p) ≤ 2)
    (h3 : ∀ v ∈ R,
      z v + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v ∩ R, z u) +
        (∑ p ∈ openNbhd H v \ R, probUnseen H prob B R p)) ≤ 1)
    (h4 : ∑ i : ι, prob i * ((B i).card : ℝ) ≤ ∑ v ∈ R, z v) :
    ∃ y : W → ℝ, IsThetaFeasible H T y ∧ (domNumTarget H T : ℝ) ≤ ∑ v : W, y v :=
  let hres := BHK2.theta_reduction_lemma H T R
    (fun S =>
      let ⟨yS, hyS, hmass⟩ := hK S
      ⟨yS, ⟨hyS.1, hyS.2.1, hyS.2.2.1, hyS.2.2.2⟩, hmass⟩)
    prob hprob_nn hprob_sum B hB_cov z hz_nn hz_supp h1 h2 h3 h4
  let ⟨y, hy, hmass⟩ := hres
  ⟨y, ⟨hy.nonneg, hy.supp, hy.condA, hy.condB⟩, hmass⟩

/-- **Theorem 5a:** Exact value $\gamma_{\{2\}}(C_4) = 3$. -/
theorem twoDomNum_cycle4 : twoDomNum cycle4 = 3 :=
  BHK2.twoDomNum_cycle4

/-- **Theorem 5b:** Sharp universal bound $8\gamma(G) \le 3\gamma_{\{2\}}(G \square C_4)$. -/
theorem twoDom_boxProd_cycle4_ge (G : SimpleGraph V)
    [DecidableRel G.Adj] [hdec : DecidableRel (G □ cycle4).Adj] :
    8 * domNum G ≤ 3 * twoDomNum (G □ cycle4) :=
  @BHK2.twoDom_boxProd_cycle4_ge _ _ _ G _ hdec

/-- **Theorem 5c:** Exact refutation of $\gamma_{\{2\}}(G \square C_4) \ge \gamma(G)\gamma_{\{2\}}(C_4)$:
there exists a finite simple graph $G$ with $\gamma_{\{2\}}(G \square C_4) < \gamma(G)\gamma_{\{2\}}(C_4)$. -/
theorem conjectureS_refutation_cycle4 :
    ∃ (GVert : Type) (_ : Fintype GVert) (_ : DecidableEq GVert)
      (G : SimpleGraph GVert) (_ : DecidableRel G.Adj)
      (_ : DecidableRel (G □ cycle4).Adj),
      twoDomNum (G □ cycle4) < domNum G * twoDomNum cycle4 :=
  ⟨BHK2.GadgetVert 4, inferInstance, inferInstance, BHK2.gadgetC4 4,
    inferInstance, (inferInstance : DecidableRel (BHK2.gadgetC4 4 □ BHK2.cycle4).Adj),
    BHK2.conjectureS_refutation_family le_rfl⟩

/-- **Theorem 6:** Universal Max-Domination Rounding. -/
theorem universal_maxDom_rounding (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (w : W → ℝ) (c : W → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1)
    (hdom : ∀ t ∈ T, 1 ≤ w t ∨ ∃ u ∈ openNbhd H t, 1 ≤ w t + w u) :
    ∃ D : Finset W, Covers H D T ∧ ∑ v ∈ D, c v ≤ ∑ v : W, c v * w v :=
  BHK2.universal_maxDom_rounding H T w c hw0 hw1 hdom

/-- **Theorem 7a:** Exact extreme-point inequality for `(y, l)`. -/
theorem extreme_point_bound {w a y l : ℝ}
    (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hl2 : l ≤ 2) (h3 : 3 * y + l ≤ 4) :
    w * y + a * l ≤ max ((2 / 3 : ℝ) * w + 2 * a) (w + a) :=
  BHK2.extreme_point_bound hw ha hy0 hy1 hl2 h3

/-- **Theorem 7b:** In a graph with girth ≥ 5 (no 3- or 4-cycles), no vertex
of any degree in a minimal counterexample to $\theta_T \ge \gamma_T$ has two degree-2 neighbors. -/
theorem no_two_deg2_neighbors_of_no_short_cycles (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (hGirth : HasNo34Cycle H)
    (hProper : ∀ R : Finset W, R.Nonempty →
      ∀ S : Finset (OutsideVert R),
        ∃ yS : OutsideVert R → ℝ,
          IsThetaFeasible (inducedMinus H R) S yS ∧
          (domNumTarget (inducedMinus H R) S : ℝ) ≤ ∑ u : OutsideVert R, yS u)
    (x v₁ v₂ : W) (hv12 : v₁ ≠ v₂)
    (hx1 : H.Adj x v₁) (hx2 : H.Adj x v₂)
    (hd1 : (openNbhd H v₁).card = 2) (hd2 : (openNbhd H v₂).card = 2) :
    ∃ y : W → ℝ, IsThetaFeasible H T y ∧ (domNumTarget H T : ℝ) ≤ ∑ u : W, y u :=
  let hres := BHK2.no_two_deg2_neighbors_of_no_short_cycles H T hGirth
    (fun R hR S =>
      let ⟨yS, hyS, hmass⟩ := hProper R hR S
      ⟨yS, ⟨hyS.1, hyS.2.1, hyS.2.2.1, hyS.2.2.2⟩, hmass⟩)
    x v₁ v₂ hv12 hx1 hx2 hd1 hd2
  let ⟨y, hy, hmass⟩ := hres
  ⟨y, ⟨hy.nonneg, hy.supp, hy.condA, hy.condB⟩, hmass⟩

/-- **Theorem 7c:** Adaptive Reduction Lemma for $\theta_T(H) \ge \gamma_H(T)$. -/
theorem adaptive_theta_reduction_lemma (H : SimpleGraph W) [DecidableRel H.Adj]
    (T R : Finset W)
    (hK : ∀ S : Finset (OutsideVert R),
      ∃ yS : OutsideVert R → ℝ,
        IsThetaFeasible (inducedMinus H R) S yS ∧
        (domNumTarget (inducedMinus H R) S : ℝ) ≤ ∑ u : OutsideVert R, yS u)
    (B : ι → Finset W) (hB_cov : ∀ i : ι, Covers H (B i) (T ∩ R))
    (hCover : ∀ μ₀ : W → Bool, ∃ μ : W → AdaptMode,
      AdaptMode.covers μ μ₀ (outsideNbhds H R) ∧
      ∃ lam z s, IsAdaptiveLPFeasible H T R B μ lam z s) :
    ∃ y : W → ℝ, IsThetaFeasible H T y ∧ (domNumTarget H T : ℝ) ≤ ∑ v : W, y v :=
  let hres := BHK2.adaptive_theta_reduction_lemma H T R
    (fun S =>
      let ⟨yS, hyS, hmass⟩ := hK S
      ⟨yS, ⟨hyS.1, hyS.2.1, hyS.2.2.1, hyS.2.2.2⟩, hmass⟩)
    B hB_cov
    (fun μ₀ =>
      let ⟨μ, hcov, lam, z, s, hLP⟩ := hCover μ₀
      ⟨μ, hcov, lam, z, s,
        ⟨hLP.1, hLP.2.1, hLP.2.2.1, hLP.2.2.2.1, hLP.2.2.2.2.1,
         hLP.2.2.2.2.2.1, hLP.2.2.2.2.2.2.1, hLP.2.2.2.2.2.2.2.1,
         hLP.2.2.2.2.2.2.2.2.1, hLP.2.2.2.2.2.2.2.2.2⟩⟩)
  let ⟨y, hy, hmass⟩ := hres
  ⟨y, ⟨hy.nonneg, hy.supp, hy.condA, hy.condB⟩, hmass⟩

/-- **Theorem 8a:** Exact harmonic identity $G(m) = H_m - \frac{1}{6}$ for $m \ge 2$. -/
theorem coveringG_nat_eq_harmonic {m : ℕ} (hm : 2 ≤ m) :
    coveringG (m : ℝ) = harmonicReal m - 1 / 6 :=
  BHK2.coveringG_nat_eq_harmonic hm

/-- **Theorem 8b:** Logarithmic upper bound $G(u) \le 1 + \ln u$ for $u \ge 1$. -/
theorem coveringG_le_one_add_log {u : ℝ} (hu : 1 ≤ u) :
    coveringG u ≤ 1 + Real.log u :=
  BHK2.coveringG_le_one_add_log hu

/-- **Theorem 8c:** Asymptotic $P \ge 18$ regular-graph `SFR₂` single-term bound
under $P - N\omega \le 1 + \ln U$. -/
theorem sfr2_largeP_core
    {N P ω U o D : ℝ}
    (hN : 6 ≤ N) (hP : 18 ≤ P) (hN_exp : Real.exp (P - 1) ≤ N)
    (hω0 : 0 ≤ ω) (hW_lt : N * ω < P)
    (hU_pos : 0 < U) (ho0 : 0 ≤ o)
    (hL1 : 2 - D ≤ N * ω)
    (ho_deg : o ≤ ((N - 1) / 2) * ω)
    (hD_U : 2 * U / N ≤ D)
    (ho_U : o ≤ 1 - ω - U / N)
    (hLog : P - N * ω ≤ 1 + Real.log U) :
    let k : ℕ := Nat.floor (N / (10 * P))
    let r : ℝ := 3 / (5 * P)
    let c : ℝ := min (1 / 2 : ℝ) (r * N * ω)
    let s : ℝ := min (1 : ℝ) (2 * r * N * D)
    (P / N) * (1 - (1 - ω) ^ k * (1 - c) + (1 - s / 2 - c) * o ^ k) ≤ ω :=
  BHK2.sfr2_largeP_core hN hP hN_exp hω0 hW_lt hU_pos ho0 hL1 ho_deg hD_U ho_U hLog

/-- **Theorem 8d:** Asymptotic $P \ge 18$ regular-graph `SFR₂` single-term bound
directly under $P - N\omega \le G(U)$. -/
theorem sfr2_largeP_of_coveringG
    {N P ω U o D : ℝ}
    (hN : 6 ≤ N) (hP : 18 ≤ P) (hN_exp : Real.exp (P - 1) ≤ N)
    (hω0 : 0 ≤ ω) (hW_lt : N * ω < P)
    (hU0 : 0 ≤ U) (ho0 : 0 ≤ o)
    (hL1 : 2 - D ≤ N * ω)
    (ho_deg : o ≤ ((N - 1) / 2) * ω)
    (hD_U : 2 * U / N ≤ D)
    (ho_U : o ≤ 1 - ω - U / N)
    (hG : P - N * ω ≤ coveringG U) :
    let k : ℕ := Nat.floor (N / (10 * P))
    let r : ℝ := 3 / (5 * P)
    let c : ℝ := min (1 / 2 : ℝ) (r * N * ω)
    let s : ℝ := min (1 : ℝ) (2 * r * N * D)
    (P / N) * (1 - (1 - ω) ^ k * (1 - c) + (1 - s / 2 - c) * o ^ k) ≤ ω :=
  BHK2.sfr2_largeP_of_coveringG hN hP hN_exp hω0 hW_lt hU0 ho0 hL1 ho_deg hD_U ho_U hG

/-- A matching on `R` with respect to adjacency `adj`: pairwise-disjoint 2-element subsets
`{a, b} ⊆ R` with `adj a b`. -/
def IsMatchingOn (adj : W → W → Prop) (R : Finset W) (M : Finset (Finset W)) : Prop :=
  (∀ e ∈ M, ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ adj a b ∧ e = {a, b}) ∧
  (M : Set (Finset W)).PairwiseDisjoint id

omit [Fintype W] in
/-- **Theorem 9a (Elementary $2/3$-Matching Bound):**
For any symmetric fractional matching $w : W \times W \to \mathbb{R}_{\ge 0}$ supported on `adj`
with $\sum_{y \in R} w(x, y) \le 1$ on $R$, there exists an integral matching $M$ on $R$ with
$\frac{1}{3} \sum_{x, y \in R} w(x, y) \le |M|$. -/
theorem exists_matching_ge_two_thirds_weight
    (adj : W → W → Prop) (R : Finset W) (w : W → W → ℝ)
    (hnonneg : ∀ x y, 0 ≤ w x y)
    (hsymm : ∀ x y, w x y = w y x)
    (hsupp : ∀ x y, 0 < w x y → x ≠ y ∧ adj x y)
    (hdeg1 : ∀ x ∈ R, ∑ y ∈ R, w x y ≤ 1) :
    ∃ M : Finset (Finset W), IsMatchingOn adj R M ∧
      (1 / 3 : ℝ) * (∑ x ∈ R, ∑ y ∈ R, w x y) ≤ (M.card : ℝ) :=
  BHK2.exists_matching_ge_two_thirds_weight adj R w hnonneg hsymm hsupp hdeg1

/-- **Theorem 9b (Concave Greedy–Fractional-Matching Cover):**
If $X \subseteq V(H)$ leaves $V(H) \setminus X \neq \emptyset$ and every $q \in R$ has
$|N_H[q]| \ge N \ge 1$ and $N_H[q] \cap X = \emptyset$, then $R$ is dominated by a subset
$D \subseteq V(H) \setminus X$ of size at most
$\frac{|V(H) \setminus X|}{N} G\!\left(\frac{|R| N}{|V(H) \setminus X|}\right)$. -/
theorem concave_greedy_matching_cover (H : SimpleGraph W) [DecidableRel H.Adj]
    {N : ℕ} (hN : 1 ≤ N)
    (X R : Finset W)
    (hF_pos : (Finset.univ \ X).Nonempty)
    (hdeg : ∀ q ∈ R, N ≤ (closedNbhd H q).card)
    (hdisj : ∀ q ∈ R, Disjoint (closedNbhd H q) X) :
    ∃ D : Finset W, D ⊆ Finset.univ \ X ∧ Covers H D R ∧
      (D.card : ℝ) ≤ ((Finset.univ \ X).card : ℝ) / (N : ℝ) *
        coveringG ((R.card : ℝ) * (N : ℝ) / ((Finset.univ \ X).card : ℝ)) :=
  BHK2.concave_greedy_matching_cover H hN X R hF_pos hdeg hdisj

/-- **Theorem 9c (Global Domination Corollary):**
If every vertex of $H$ has $|N_H[q]| \ge N \ge 1$, then $\gamma(H) \le \frac{n}{N} G(N)$. -/
theorem domNum_le_coveringG (H : SimpleGraph W) [DecidableRel H.Adj]
    [Nonempty W] {N : ℕ} (hN : 1 ≤ N)
    (hdeg : ∀ q : W, N ≤ (closedNbhd H q).card) :
    (domNum H : ℝ) ≤ (Fintype.card W : ℝ) / (N : ℝ) * coveringG (N : ℝ) :=
  BHK2.domNum_le_coveringG H hN hdeg

end PalomarBHK2
