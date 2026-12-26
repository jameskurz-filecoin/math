module

public import StsExactLinear.TwoColoringCLL
public import StsExactLinear.BipartiteTraceTransfer
public import StsExactLinear.LinearConstantAndCycles
public import StsExactLinear.ExponentBudgetLP
public import StsExactLinear.OpenCliqueRepair

/-!
# Root Library for `StsExactLinear`: Exact Linear Term and `6/7 + ε` Power Saving for Steiner Triple Systems

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Re-exports all five verified core pillars (41 public theorems) of the deterministic finite
combinatorial, algebraic, real-analytic, and rational LP backbone of the companion manuscript:

1. `StsExactLinear.TwoColoringCLL` (11 theorems): two-coloring injective cell encoding,
   identity-extension constant row-sum identity, cell-degree domination, Brégman factorial-mean
   monotonicity, reverse-order partition-sum bound under Carlen--Lieb--Loss, and two-end log-sum
   recoloring inequality.
2. `StsExactLinear.BipartiteTraceTransfer` (6 theorems): conflict-degree `≤ 2` bound for
   fixed-point-free partial permutations, exact 3-matching decomposition (used in the reserve
   deficit bijection), bipartite trace-transfer splitting inequality, and off-diagonal codegree
   substochasticity.
3. `StsExactLinear.LinearConstantAndCycles` (9 theorems): dense correction derivative
   `6 f'(t) = 3t/(1+t) - t`, exact linear constant identity `log 2 - 1/3 + f(1) = 1/12 + (log 2)/2`,
   exact Stirling `log(2πH)` cancellation, exact Eulerian/bipartite factor identity
   `log((2s)!/(2^s (s!)^2)) + 2 g(s) = g(2s)`, and cycle-closure entropy inequality & harmonic
   log bound.
4. `StsExactLinear.ExponentBudgetLP` (8 theorems): exact LP duality lower bounds `6/7` and `10/11`,
   strict nonattainment at both endpoints, full rational certification of the `6/7 + ε` family
   (cycle margin `23ε/30`), concrete wide-margin `43/50` corollary (`H ≍ n^{0.4295}`, headroom
   `1/1000`, margin `3/2000`), and conditional cluster-expansion-free `10/11 + ε` LP budget (`43ε/60`).
5. `StsExactLinear.OpenCliqueRepair` (7 theorems): majority pairing theorem, asymmetric
   bad-avoidance pairing theorem, explicit quantitative Phase 1 / Phase 2 margins,
   operation/deficit/retirement budget, prefix budgets, and reserve-clique completion divisibility.
-/
