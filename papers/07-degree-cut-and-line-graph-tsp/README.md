# Half-Integral Metric TSP on Degree-Cut Graphs and Line Graphs: Formalized Integrality Gaps, Universal $7/6$ Bounds for $3$-Connected Line Graphs, and Modular $4/3$ Gluing

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Lean 4 library](../../lean/metric-tsp/) · [Exact verifiers](verify/)

## Plain-English Summary

This paper tackles four linked fronts in the Traveling Salesman Problem (TSP) on half-integral Held–Karp LP solutions and line graphs, pairing machine-checked Lean 4.37 proofs with analytic extensions and exact censuses:

1. **Degree-cut half-integral TSP ($\frac{187}{128}$):** Every $4$-regular graph on $n \ge 5$ vertices with no nontrivial $4$-edge cut has Held–Karp integrality gap at most $\frac{187}{128} \approx 1.46094$ for every metric cost and every $n \ge 5$ (no $O(1/n)$ error term), improving the peer-reviewed Klein–Taziki bound of $1.4671$ with a full graph-level Lean 4 proof.
2. **Weighted cubic line graphs ($\frac{7}{6}$ and $\frac{17}{15}$) vs. sharp bridgeless jump ($\frac{4}{3}$):** Line graphs of $3$-edge-connected cubic graphs achieve all-cost gap $\le \frac{7}{6}$ (and $\frac{17}{15}$ when cyclically $5$-edge-connected), while dropping $3$-edge-connectivity to bridgelessness jumps the exact supremum all the way to $\frac{4}{3}$, with an explicit $39$-city positive metric achieving $\frac{391}{327} > \frac{7}{6}$ (where Lean 4 certifies the graph-level scaled/shifted half-vector cost and Eulerian tour lower bound via `TSP.Theta.Diamonds.metricPrices`, and the complete metric construction, Held–Karp optimality, and transfer of the lower bound are proved in the written argument).
3. **Universal $\frac{7}{6}$ Graphic TSP and simple $2$-ECSS on all $3$-connected line graphs:** Extending beyond cubic graphs to arbitrary vertex degrees, every simple graph $G$ whose line graph $L(G)$ is $3$-vertex-connected admits a Graphic TSP tour and a simple $2$-edge-connected spanning subgraph of size at most $\frac{7}{6}\lvert V(L(G))\rvert$ (improving the $\frac{4}{3}$ claw-free bound of Mömke and Svensson), whereas $2$-connected line graphs jump sharply back to $\frac{4}{3}$.
4. **Modular $4/3$ gluing and universal cubic root certificates (Theorems C and W):** Split-Edmonds gluing lifts $4/3$ tour distributions across $4$-edge cuts to arbitrary depth, gives $\frac{6}{5}$ on the non-Hamiltonian $70$-vertex Meredith graph, certifies every $3$-edge-connected cubic line graph (including all snarks) at every root and pairing, and extends to compatible triangle-and-square decompositions.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| Degree-cut half-integral TSP: $\mathrm{Gap} \le \frac{187}{128} = 1.4609375$ | All degree-cut $4$-regular graphs ($n \ge 5$), all costs $c \ge 0$ | Lean 4 (`TSP.Graph.degreeCut187`, explicit `PolytopeFacts` interface) |
| Weighted cubic line graphs: $\mathrm{Gap} \le \frac{7}{6}$ ($3$-EC) and $\frac{17}{15}$ (cyclically $5$-EC) | All simple $3$-EC / cyc-$5$-EC cubic graphs (planar or non-planar) | Lean 4 (`TSP.Graph.Cubic.sevenSixths`, `seventeenFifteenths`, explicit `Edmonds`/`Cographic`) |
| Sharp bridgeless jump to $\frac{4}{3}$ & explicit $39$-city positive metric ($\frac{391}{327} > \frac{7}{6}$) | Diamond chains $B_k$ | Lean 4 graph-level cost & Eulerian tour lower bound (`TSP.Theta.Chains.lower`, `TSP.Theta.Diamonds.metricPrices`); complete metric construction, Held–Karp optimality & transfer in written proof |
| Universal $\frac{7}{6}$ Graphic TSP, vertex-potential TSP, and simple $2$-ECSS | All finite simple graphs $G$ ($\lvert E\rvert \ge 4$) with $3$-connected $L(G)$ | Analytic proof building on Lean `TSP.Graph.Cubic.sevenSixths` |
| Modular $4$-cut gluing, unit-edge lifting, and Universal Cubic Root Certificates (Theorem C) | All simple $3$-EC cubic line graphs (all roots, all 3 pairings) | Lean 4 (`TSP.Graph.Split.*`, `TSP.UnitLift.*`, `TSP.Graph.Cubic.allPairings`, `TSP.RootExamples.*`) |
| Compatible Triangle-and-Square Routing (Theorem W) & 8.48M degree-cut census ($n \le 16$) | Triangle-and-square $4$-regular graphs; all $n \le 16$ degree-cut blocks | Local table in Lean (`TSP.Planar43.Square.*`); global lift on paper; C++/Python verifiers (`verify/codex_round11_*`) |

## Scope Boundaries

- Every Lean 4 declaration in `lean/metric-tsp/` compiles under Lean 4.37.0 with zero `sorry`, zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- Classical textbook polytope and tree-packing theorems (Edmonds' matching polytope, transfer-current spanning tree laws, Edmonds–Johnson $O$-join, and Nash-Williams–Tutte packing) are passed explicitly as Lean structure hypotheses in `TSP/Interfaces.lean` and `TSP/Moonshot.lean` rather than postulated as axioms.
- Metric shortcutting, arbitrary-degree core reduction and fake-cycle cubic expansion (Theorems 4.1–4.3), the Meredith $\frac{6}{5}$ instantiation, the global lift of Theorem W, and finite censuses are proved analytically in the paper and cross-checked by deterministic scripts in `verify/`.

## Reproducing Locally

```sh
# 1. Lean 4.37 build & standard-axiom audit
(cd ../../lean/metric-tsp && lake build TSP && lake env lean Audit.lean)

# 2. Exact rational & source-audit replays
python3 verify/verify_round14_halfint.py --audit
```
