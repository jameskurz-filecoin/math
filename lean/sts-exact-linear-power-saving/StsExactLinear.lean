module

public import StsExactLinear.TwoColoringCLL
public import StsExactLinear.BipartiteTraceTransfer
public import StsExactLinear.LinearConstantAndCycles
public import StsExactLinear.ExponentBudgetLP
public import StsExactLinear.OpenCliqueRepair

/-!
# Root Library for Paper 18: Exact Linear Term and Polynomial Power Saving for Steiner Triple Systems

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Re-exports all five verified core pillars of the deterministic finite combinatorial, algebraic,
real-analytic, and rational LP backbone of Paper 18:

1. `StsExactLinear.TwoColoringCLL`: two-coloring injective cell encoding, identity-extension
   constant row-sum identity, cell-degree domination, Brégman factorial-mean monotonicity,
   reverse-order partition-sum bound under Carlen--Lieb--Loss, and two-end log-sum recoloring
   inequality.
2. `StsExactLinear.BipartiteTraceTransfer`: conflict-degree `≤ 2` bound for fixed-point-free partial
   permutations, exact 3-matching decomposition, bipartite trace-transfer splitting inequality
   `∑_{x ≠ y} c_{xy}^2 ≤ 3 H^2 B`, and off-diagonal codegree substochasticity.
3. `StsExactLinear.LinearConstantAndCycles`: dense correction derivative `6 f'(t) = 3t/(1+t) - t`,
   exact linear constant identity `log 2 - 1/3 + f(1) = 1/12 + (log 2)/2`, exact Stirling
   `log(2πH)` cancellation, exact Eulerian/bipartite factor identity
   `log((2s)!/(2^s (s!)^2)) + 2 g(s) = g(2s)`, and cycle-closure entropy inequality & harmonic
   log bound.
4. `StsExactLinear.ExponentBudgetLP`: exact LP duality lower bound `22/23`, full rational
   certification of the `22/23 + ε` family, concrete wide-margin `24/25` corollary (`H ≍ n^{0.4794}`),
   and conservative `0.9995` fallback.
5. `StsExactLinear.OpenCliqueRepair`: majority pairing theorem, asymmetric bad-avoidance pairing
   theorem, explicit quantitative Phase 1 / Phase 2 margins, operation/deficit/retirement budget,
   and reserve-clique completion divisibility.
-/
