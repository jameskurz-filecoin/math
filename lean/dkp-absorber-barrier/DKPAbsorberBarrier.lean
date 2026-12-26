module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.TriangleBarrier
public import DKPAbsorberBarrier.UniversalBarrier
public import DKPAbsorberBarrier.ConnectivityAndSplitGrid
public import DKPAbsorberBarrier.MasterReduction
public import DKPAbsorberBarrier.MultisetTradeBase
public import DKPAbsorberBarrier.MultisetTradeQ4
public import DKPAbsorberBarrier.MultisetTradeQ5
public import DKPAbsorberBarrier.MultisetTradeQ5Close
public import DKPAbsorberBarrier.RankAndUpperBound
public import DKPAbsorberBarrier.DAbsEndToEnd

/-!
# Root Library: Formalized Lower Bounds for q = 3, 4, 5 and Auxiliary All-q Results (DKP Conjecture 11.3)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Imports all eleven end-to-end finite graph theory and linear-algebra modules:
1. `DKPAbsorberBarrier.Basic`: `K_q`-decompositions, `K_q`-absorbers (DKP Definition 1.7),
   closed `K_q`-trades, minimality ↔ edge-connectedness, connected `(q-1)`-regular bipartite
   circulant leaves `L(q, m)` on `2mq` vertices, and the Doubling Reduction.
2. `DKPAbsorberBarrier.TriangleBarrier`: Zero-topology-axiom combinatorial 2-manifold edge-gluing
   engine (`χ + k ≤ 2c`), closed `K_3`-trade Euler bound `e ≥ 3v - 6`, full end-to-end resolution
   of DKP Conjecture 11.3 lower bound for `q = 3` (`e(H) ≥ 3|U| + (ℓ - 3) > 3|U|`, strict
   non-attainment), and the explicit connected `Fin 23` counterexample `C_6 + 2 Oct`.
3. `DKPAbsorberBarrier.UniversalBarrier`: Local Degree-Forcing Lemma, 1-step discharging proving
   the universal `K_q`-absorber density barrier `e(A')/|U| ≥ q - 2q/((q-1)^2 + 2)` (strictly
   beating DKP Corollary 11.2's `q - 1` for all `q ≥ 4`), and exact `(q-1) × (q-1)` Grid Trade
   tightness for all `q ≥ 3`.
4. `DKPAbsorberBarrier.ConnectivityAndSplitGrid`: Sharp `4`-vertex-connectivity `κ(G) ≥ 4` for
   all `q ≥ 4`, explicit 2-node Split-Grid minimal trade on `2(q-1)^2 + 2` vertices with explicit
   `4`-vertex separator, end-to-end linear-algebra proof of non-trivial hinge infinitesimal flexes
   in `ℝ^q` for all `q ≥ 5`, and rigidity-patching deficit `binom(q+1, 2) > 4q - 4` for `q ≥ 6`.
5. `DKPAbsorberBarrier.MasterReduction`: Exact Master `V_{≥ 3}` Identity for all `q ≥ 4`,
   neighbor forcing for `V_2^{(≥ 2)}`, and strict `e(G) > q|V(G)|` whenever `V_2^{(1)} = ∅`.
6. `DKPAbsorberBarrier.MultisetTradeBase`: Multiset signed-family shadow, exact ordered-pair
   boundary, simultaneous twin-merge induction steps for open and closed families (all `q ≥ 4`),
   maximal twin-pair extraction, and lifting of simple closed `K_q`-trades to minimal closed
   multiset families.
7. `DKPAbsorberBarrier.MultisetTradeQ4`: End-to-end multiset simultaneous induction at `q = 4`
   (`w(F) ≥ 2|V(F)| - 4`), sharp simple closed `K_4`-trade bound `e(G) ≥ 4|V(G)| - 8`, and
   full end-to-end proof of `d_abs(K_4) ≥ 4` (`e(H) ≥ 4|U| + 6 > 4|U|`) with strict non-attainment.
8. `DKPAbsorberBarrier.MultisetTradeQ5`: Low-vertex structure, exact 3-low classification
   (triple-partner vs. `xyzcc`), pair-graph bipartiteness and growth step, Formula (7) component
   boundary identity, small dense bipartite classification, and replacement preservation at `q = 5`.
9. `DKPAbsorberBarrier.MultisetTradeQ5Close`: Pair-graph component partition, all §6 local
   replacements (`K_{3,2}`, `K_{3,3}` with `H = K` and `H ≠ K`), `60`-scaled integer charging,
   end-to-end multiset simultaneous induction at `q = 5` (`w(F) ≥ 2|V(F)| - 4`), sharp simple
   closed `K_5`-trade bound `e(G) ≥ 5|V(G)| - 10`, and full end-to-end proof of `d_abs(K_5) ≥ 5`
   (`e(H) ≥ 5|U| + 10 > 5|U|`) with strict non-attainment.
10. `DKPAbsorberBarrier.RankAndUpperBound`: Weighted bipartite rank inequality over arbitrary
    fields `K` (including characteristic `2`), DKP Lemma 5.1 rooted `2`-density concatenation
    principle, arithmetic density-preservation steps for star transformers and bridge layers,
    graph-level `4`-degeneracy edge bound, and arbitrarily tight `q + ε` depth selection.
11. `DKPAbsorberBarrier.DAbsEndToEnd`: Exact DKP Definitions 1.8–1.10 (`DensLe`, `Admissible`,
    `dAbs`) on `ℕ`, embedded circulant leave `L(q, 1)`, strict non-attainment (`Admissible q r → q < r`),
    and literal end-to-end threshold lower bounds `dAbs q ≥ q` for `q = 3, 4, 5`.
-/
