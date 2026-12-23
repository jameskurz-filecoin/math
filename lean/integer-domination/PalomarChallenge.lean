module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Integer Domination on Cartesian Products (Brešar–Henning–Klavžar)

Comparator Challenge for James Kurz, *Integer Domination on Cartesian Products:
the Brešar–Henning–Klavžar Inequality for k >= 3 in Lean 4 and Bounds for k = 2*
(Zenodo `10.5281/zenodo.25581436`, Hexagon `hexagon:2612.06760v1`).
Imports only Mathlib and states `bhk_three`, `bhk_k_ge_min`, `Rung.seven_mul_tau_le`,
`two_universal`, and `two_of_either_bound200`.
-/

@[expose] public section
namespace PalomarBHK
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

/-- A `{k}`-dominating function on `G`: every closed neighborhood sums to at least `k`. -/
def Demand (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (f : V → ℕ) : Prop :=
  ∀ v, (∑ u ∈ closedNbhd G v, f u) ≥ k

/-- Integer `{k}`-domination number $\gamma_{\{k\}}(G)$ (Domke et al. 1991;
Brešar–Henning–Klavžar 2006). Capping vertex weights at `k` leaves the minimum unchanged. -/
noncomputable def gamma_k (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ f : V → ℕ, Demand G k f ∧ (∀ v, f v ≤ k) ∧ ∑ v, f v = m}

/-- A capacity-60 integer packing weight: every closed neighborhood has total weight $\le 60$. -/
def Cap (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ) : Prop :=
  ∀ v, ∑ u ∈ closedNbhd G v, w u ≤ 60

/-- Capacity-60 packing ratio bound: $(\frac{1}{60}\sum_v w(v)) \le \frac{r}{1000}\,\gamma(G)$
for every capacity-60 packing `w` (so `Bound G 200` means packing ratio $\le 1/5$). -/
def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ w, Cap G w → 1000 * ∑ v, w v ≤ 60 * r * gamma G

/-- Brešar–Henning–Klavžar inequality at demand `k = 3`:
$\gamma(G)\gamma(H) \le \gamma_{\{3\}}(G \square H)$ for all finite simple graphs `G`, `H`. -/
theorem bhk_three (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    gamma G * gamma H ≤ gamma_k (G □ H) 3 := by sorry

/-- Brešar–Henning–Klavžar inequality for every integer demand `k ≥ 3`:
$\gamma(G)\gamma(H) \le \gamma_{\{k\}}(G \square H)$ for all finite simple graphs `G`, `H`. -/
theorem bhk_k_ge_min (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (k : ℕ) (hk : 3 ≤ k) :
    gamma G * gamma H ≤ gamma_k (G □ H) k := by sorry

/-- Universal `k = 2` product bound:
$289\,\gamma(G)\gamma(H) \le 384\,\gamma_{\{2\}}(G \square H)$ for all finite simple graphs. -/
theorem two_universal (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    289 * gamma G * gamma H ≤ 384 * gamma_k (G □ H) 2 := by sorry

/-- Exact `k = 2` BHK inequality when either factor has capacity-60 packing ratio $\le 1/5$. -/
theorem two_of_either_bound200 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (h : Bound G 200 ∨ Bound H 200) :
    gamma G * gamma H ≤ gamma_k (G □ H) 2 := by sorry

namespace Rung
variable {E V' : Type*} [DecidableEq E]

/-- `C` is a transversal hitting every hyperedge index `x ∈ U` via incidence family `B`. -/
def Hits (B : V' → Finset E) (U : Finset E) (C : Finset V') : Prop :=
  ∀ x ∈ U, ∃ v ∈ C, x ∈ B v

/-- `w` is a capacity-3 integer packing on `U`: every vertex `v` meets weight at most 3. -/
def Fits (B : V' → Finset E) (U : Finset E) (w : E → ℕ) : Prop :=
  ∀ v, ∑ x ∈ U ∩ B v, w x ≤ 3

/-- Transversal number $\tau$ of the finite hypergraph `(U, B)`. -/
noncomputable def tau (B : V' → Finset E) (U : Finset E) : ℕ :=
  sInf {j | ∃ C, Hits B U C ∧ C.card = j}

/-- Capacity-3 integer packing number $\nu_3$ of the finite hypergraph `(U, B)`. -/
noncomputable def nu3 (B : V' → Finset E) (U : Finset E) : ℕ :=
  sSup {j | ∃ w, Fits B U w ∧ (∑ x ∈ U, w x) = j}

/-- Sharp capacity-3 hypergraph transversal inequality:
$7\,\tau \le 2(|U| + \nu_3)$ for every finite family of nonempty hyperedges covering `U`. -/
theorem seven_mul_tau_le [DecidableEq V'] {B : V' → Finset E} {U : Finset E}
    (valid : ∀ i ∈ U, ∃ v, i ∈ B v) :
    7 * tau B U ≤ 2 * (U.card + nu3 B U) := by sorry

end Rung
end PalomarBHK
