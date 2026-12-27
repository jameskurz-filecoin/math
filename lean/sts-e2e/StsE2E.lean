module

public import StsE2E.Defs
public import StsE2E.PermanentAndBregman
public import StsE2E.EntropyTwoEndAndTransfer
public import StsE2E.LinearAlgebraAndReserveBijection
public import StsE2E.GaussianTakagiAndCluster
public import StsE2E.ComplexZeroFreeMatching
public import StsE2E.ComplexZeroFreeCluster
public import StsE2E.InverseGammaSaddle
public import StsE2E.PartitionCumulants
public import StsE2E.MatchingPolyAndTrace
public import StsE2E.AlternatingCycleAndGurvits
public import StsE2E.MatrixFreedman
public import StsE2E.MatrixFreedmanPeeling
public import StsE2E.ColoredSwitchCombinatorics
public import StsE2E.ColoredSwitchConcentration
public import StsE2E.DenseRatioAndTriangles
public import StsE2E.SinkhornScaling
public import StsE2E.SinkhornAndMixing
public import StsE2E.CoarseLevelRatio
public import StsE2E.SparseFluctuations
public import StsE2E.FiniteAssembly
public import StsE2E.ReserveDeficit
public import StsE2E.WeightedDeletion
public import StsE2E.SparseCoarseRatioMain

/-!
# End-to-End Formalization of Counting Steiner Triple Systems (`StsE2E`) — Verified Components

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Lean 4.37.0 results for Paper 18 v3. See Milestone 4 below for the scope boundary.

## Milestone 1 (Foundations, §2, §6, §8, Appendix A)
- `StsE2E.Defs`: native Mathlib definitions of `Triple`, `IsPartialSTS`, `IsSTS`, `stsCard`,
  `leaveGraph`, `linkMatching`, `ReserveSplit` (with exact block-count identity), and
  `DenseTriangleDecompProp` (BKLO + Dross `δ(G) ≥ 0.93 H`).
- `StsE2E.PermanentAndBregman`: first-principles proofs of the Carlen–Lieb–Loss permanent
  inequality (real & complex), Brégman's permanent inequality, the Kahn–Lovász matching bound,
  the weighted Shannon entropy chain rule, rank uniformity, and Birkhoff–von Neumann substochastic
  completion.
- `StsE2E.EntropyTwoEndAndTransfer`: unconditional proofs of Theorem 2.1 (two-coloring second
  moment), Theorem 2.2 (random-order two-end exchangeability), Lemma 2.3 (cycle-closure entropy),
  and Theorem 2.4 (bipartite trace-transfer 3-matching split & `tr(A^4)` bound).
- `StsE2E.LinearAlgebraAndReserveBijection`: Lemma 8.1 fixed-point-free involution bijection
  `ψ_{v,c} = π_c ∘ π_v`, §6 3-eigenspace orthogonal decomposition of `K_k □ K_w`, App. A & §6
  exact Sinkhorn endpoint/five-term/reversal identities, exact linear constant `1/12 + (log 2)/2`,
  Stirling cancellation, and exact rational LP dual/primal certificates for `6/7 + ε` and `43/50`.

## Milestone 2 (Complete Section 3: Matching Polynomial, Trace Expansion, Stability, Gurvits & Matrix-Freedman Peeling)
- `StsE2E.GaussianTakagiAndCluster`: Takagi factorization, complex Gaussian Wick representation,
  and Lemma 3.1 (parts i–ii, Gaussian completion & covariance perturbation).
- `StsE2E.ComplexZeroFreeMatching`: matching polynomial `matchingPoly` / `normPmPoly`, Wick
  representation, block-pinching interpolation/IBP, and Theorem 3.2(i) complex zero-free region.
- `StsE2E.ComplexZeroFreeCluster`: BBF cluster ratio bound, radial logarithm specification,
  and Theorem 3.2(ii) uniform log-derivative/cluster bound.
- `StsE2E.InverseGammaSaddle`: inverse-Gamma integral representation, outer-tail bound, central
  Laplace saddle analysis, Theorem 3.2(iii), and Cauchy truncation.
- `StsE2E.PartitionCumulants`: Stirling perfect-matching base, `λ_r` asymptotics, Taylor/Bell
  exponential & logarithm recursions, Finpartition Möbius inversion, `log W_B` cumulant identity,
  and uniform `|κ_i|` bounds.
- `StsE2E.MatchingPolyAndTrace`: connected multigraph root/leaf/excess/cycle bounds, exact
  `L̃_1`, `L̃_2`, `L̃_3` estimates, `tr(B^2)`/`tr(B^3)`/`tr(B^4)` bounds, and Proposition 3.4
  (direct trace expansion for both non-regular and regular graphs).
- `StsE2E.AlternatingCycleAndGurvits`: Lemma 3.5 Granet–Joos alternating-cycle edge-marginal
  stability, Lemma 3.7 Gurvits binary-board permanent lower bound, and Lemma 3.8 centered `2m`-th
  trace-moment & spectral tail bound.
- `StsE2E.MatrixFreedman`: Cauchy–Binet, dyadic Lie–Trotter, weak log-majorization, Golden–Thompson
  trace inequality, and Tropp's scalar-variance Matrix Freedman inequality.
- `StsE2E.MatrixFreedmanPeeling`: stopped peeling martingale, triangle-survival recursion,
  discrete Jensen lower bound, and Theorem 3.6 fixed-expander peeling lower bound.

## Milestone 3 (Section 4 Props 4.1–4.2 & Appendix A.1–A.3: Colored Switching, Dense Ratio, Sinkhorn Scaling & Augmenting-Path Mixing)
- `StsE2E.ColoredSwitchCombinatorics`: alternating-path decomposition, colored switch bijection
  (`lem:app-colored-switch`), reversible move lists & exact rate-1 endpoint conservation
  (`lem:app-regular-rates`), and line-graph Laplacian spectral & square identities (`lem:app-laplacian`).
- `StsE2E.ColoredSwitchConcentration`: common Bernstein concentration (`prop:app-bernstein`),
  Cook–Goldstein–Johnson Lemma 6.6 (`thm:app-cgj`), degree & spectral concentration
  (`prop:app-spectrum`), common-neighbor & two-step link return bounds (`prop:app-local`),
  typical-event fibre-invariance (`lem:app-fibre-inv`), and Proposition 4.1.
- `StsE2E.DenseRatioAndTriangles`: exact `tr(A^3) = 6 τ(P)` and double-counting identities,
  root-triangle variance (`prop:app-tau-var`), two-anchor triangle expectation
  (`prop:app-two-anchor-tr`), and Proposition 4.2 dense-regime consecutive level ratio.
- `StsE2E.SinkhornScaling`: spectral & `ℓ^∞ → ℓ^∞` resolvent bounds (`lem:app-inv-sup`),
  ambient-graph Sinkhorn uniqueness, convergence & multiplier bounds (`prop:app-scaling`),
  and root-free scaling comparison with all three root-averaged moments (`lem:app-root-free`).
- `StsE2E.SinkhornAndMixing`: simple forward/reverse augmenting-path toggling bijection & exact
  Sinkhorn path-weight reversal (`lem:app-path-rev`), row-sum & entrywise mixing estimates
  (`lem:app-row-sums`), two-subspace block expansion by induction (`prop:app-block-exp`), and
  deterministic walk upper bounds (`lem:app-exceptional-out`).
- `StsE2E.CoarseLevelRatio`: exact global balance on simple augmenting paths, exact nominal scale
  ratio (`eq:app-F0-ratio`), equal-end & deterministic root-averaged gap-2 simplicity bounds
  (`prop:app-simplicity`), simple-vs-walk deterministic dominance, and Proposition A.20 coarse
  consecutive level ratio & nonemptiness propagation assembly.

## Milestone 4 (partial)

- CyclicPacking gives packing-level nonemptiness down to leave degree two.
- SparseForward and SparseFluctuations prove walk and moment estimates.
- SparseLevelRatio and SparseTail reduce the sparse ratio and log sum to path-mean bounds.
- LevelLedger, NativeCounts, RepairCount, StirlingLedger and Enumeration give the exact
  telescopes, the reconstruction cost and the effective reserve ledger.
- SparseCoarseRatioMain controls exceptional sets and reduces A.20 to typical means.
- WeightedDeletion proves the exact test identity and ambient invariance.
- SignedLinks and SharpPathRatio give exact root identities and the sharp ratio reduction.
- DegreeBalance, PinTail and PinEndpoints give regular maximality and both endpoint costs.
- ReserveChoice chooses the integral reserve. FiniteAssembly connects the local estimates.
- ReserveDeficit gives the joint reserve tail, masked degree bounds and a popular reserve.
- AsymptoticReduction proves the two rates conditional on SectionEstimates and
  DenseTriangleDecompProp. The former consists of outstanding internal estimates.
  The latter is the BKLO–Dross literature hypothesis.
-/
