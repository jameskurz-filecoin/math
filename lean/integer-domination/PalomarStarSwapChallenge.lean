module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Star-Swap Potentials, Roman Vizing, and k-Rainbow Domination in Cartesian Products

Comparator Challenge for James Kurz, *Star-Swap Potentials, Roman Vizing at 1/2,
and O(1) / Exact-1 (k >= 4) k-Rainbow Domination in Cartesian Products*.
Imports only Mathlib and states the flagship finite-graph theorems:
`tauK_star_swap_hand`, `roman_vizing_two_fifths`, `rainbow_vizing_four_minus_two_div_k`,
`rainbow_vizing_ge_one_of_four_le`, `gamma_box_box_ge_of_four_le`, and `vizing_of_tau3_robust`.
-/

@[expose] public section
namespace PalomarStarSwap
open Finset
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Closed neighborhood $N_G[v] = \{u \in V : u = v \lor G.\mathrm{Adj}\, v\, u\}$. -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u = v ∨ G.Adj v u)

/-- Closed neighborhood $N_G[S] = \bigcup_{v \in S} N_G[v]$ of a vertex subset `S`. -/
def closedNbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNbhd G)

/-- `S` dominates (covers) a target vertex subset `U` in `G`. -/
def Covers (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) : Prop :=
  U ⊆ closedNbhdSet G S

/-- Minimum size of a vertex set dominating a target subset `U` in `G`. -/
noncomputable def gammaSet (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, Covers G S U ∧ S.card = k}

/-- Classical domination number $\gamma(G)$ of a finite simple graph `G`. -/
noncomputable def gamma (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  gammaSet G Finset.univ

/-- Domination-deficit functional $\tau_k(G) = \min_{D \subseteq V(G)} (k|D| + |V(G) \setminus N_G[D]|)$. -/
noncomputable def tauK (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : Finset V, k * D.card + (univ \ closedNbhdSet G D).card = m}

/-- A Roman dominating function assigns values in `{0, 1, 2}` so that every vertex
labeled `0` has a neighbor labeled `2`. -/
def IsRomanDom (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 2

/-- Roman domination number $\gamma_R(G)$ of a finite simple graph `G`. -/
noncomputable def gammaRoman (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, IsRomanDom G f ∧ ∑ v, f v = m}

/-- A `k`-rainbow dominating function assigns a subset of `Fin k` to each vertex so that every
vertex receiving `∅` sees every color `c : Fin k` on its open neighborhood. -/
def IsRainbowDom (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (f : V → Finset (Fin k)) : Prop :=
  ∀ v : V, f v = ∅ → ∀ c : Fin k, ∃ u : V, G.Adj v u ∧ c ∈ f u

/-- `k`-rainbow domination number $\gamma_{rk}(G)$ of a finite simple graph `G`. -/
noncomputable def gammaRainbow (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ f : V → Finset (Fin k), IsRainbowDom G k f ∧ ∑ v : V, (f v).card = m}

/-- By-hand Star-Swap inequality for all finite simple graphs `G, H` and all integers `k ≥ 1`:
$\tau_k(G)\tau_k(H) \le (3k - 1)|D| + |V(G \square H) \setminus N[D]|$. -/
theorem tauK_star_swap_hand (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {k : ℕ} (hk : 1 ≤ k) (D : Finset (V × W)) :
    tauK G k * tauK H k ≤ (3 * k - 1) * D.card + (univ \ closedNbhdSet (G □ H) D).card := by sorry

/-- Roman Vizing bound: $2\,\gamma_R(G)\gamma_R(H) \le 5\,\gamma_R(G \square H)$
for all finite simple graphs `G, H`. -/
theorem roman_vizing_two_fifths (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    2 * gammaRoman G * gammaRoman H ≤ 5 * gammaRoman (G □ H) := by sorry

/-- Universal $O(1)$ `k`-rainbow Vizing bound:
$k\,\gamma_{rk}(G)\gamma_{rk}(H) \le (4k - 2)\,\gamma_{rk}(G \square H)$
for all finite simple graphs `G, H` and all integers `k ≥ 1`. -/
theorem rainbow_vizing_four_minus_two_div_k (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    k * gammaRainbow G k * gammaRainbow H k ≤ (4 * k - 2) * gammaRainbow (G □ H) k := by sorry

/-- Exact constant `1` cross-product `k`-rainbow Vizing bound for all `k ≥ 4`:
$\gamma(G)\gamma(H) \le \gamma_{rk}(G \square H)$. -/
theorem rainbow_vizing_ge_one_of_four_le (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {k : ℕ} (hk : 4 ≤ k) :
    gamma G * gamma H ≤ gammaRainbow (G □ H) k := by sorry

/-- Three-factor Vizing bound: $\gamma(G)\gamma(H) \le \gamma((G \square H) \square K)$
for all finite simple graphs `G, H, K` with $|V(K)| \ge 4$. -/
theorem gamma_box_box_ge_of_four_le {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph U)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    [DecidableRel (G □ H).Adj] [DecidableRel ((G □ H) □ K).Adj]
    (hK : 4 ≤ Fintype.card U) :
    gamma G * gamma H ≤ gamma ((G □ H) □ K) := by sorry

/-- Robust $\tau_3$ criterion for Vizing's conjecture:
if $8\,\gamma(G)\gamma(H) \le \tau_3(G)\tau_3(H)$, then $\gamma(G)\gamma(H) \le \gamma(G \square H)$. -/
theorem vizing_of_tau3_robust (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hrob : 8 * gamma G * gamma H ≤ tauK G 3 * tauK H 3) :
    gamma G * gamma H ≤ gamma (G □ H) := by sorry

end PalomarStarSwap
