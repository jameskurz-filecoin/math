module

public import ChiGnpE2E.GraphProb
public import ChiGnpE2E.ColoringBridge
public import ChiGnpE2E.Theorem13Start
public import ChiGnpE2E.Asymptotics
public import ChiGnpE2E.TiltedLocalCLT
public import ChiGnpE2E.Theorem13EndToEnd
public import ChiGnpE2E.Theorem13Complete
public import ChiGnpE2E.Engine1EquitableSecondMoment
public import ChiGnpE2E.OverlapLandscape
public import ChiGnpE2E.TameMassAndEngine2
public import ChiGnpE2E.Engine2Asymptotics
public import ChiGnpE2E.RegionIIAsymptotics
public import ChiGnpE2E.RegionIIIAndMainEngine2
public import ChiGnpE2E.Engine1DoobDP
public import ChiGnpE2E.Engine1DoobRecursion
public import ChiGnpE2E.Engine1MajorArc
public import ChiGnpE2E.Engine1MajorArcCore
public import ChiGnpE2E.Engine1MajorArcShift
public import ChiGnpE2E.Engine1MajorArcRatio
public import ChiGnpE2E.Engine1RowStep
public import ChiGnpE2E.Engine1BackwardDP
public import ChiGnpE2E.Engine1ThresholdAndRegionI
public import ChiGnpE2E.Engine1RegionII
public import ChiGnpE2E.Engine1RegionIII
public import ChiGnpE2E.MainTheorem11
public import ChiGnpE2E.GenericSecondMoment
public import ChiGnpE2E.Theorem14Equitable
public import ChiGnpE2E.Theorem14StepAndMultistep
public import ChiGnpE2E.Theorem14EquitableMain
public import ChiGnpE2E.Theorem11bAnd14bGnm
public import ChiGnpE2E.Theorem11cAnd14bGnp
public import ChiGnpE2E.Theorem11cAnd14bGnpExt
public import ChiGnpE2E.Theorem15Part1LLNAndCLT
public import ChiGnpE2E.Theorem15Part2QuietPlanting

/-!
# End-to-End Lean 4.37.0 Formalization of Sharp Chromatic Concentration (`ChiGnpE2E`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Complete end-to-end formalization across 34 proof modules on native Mathlib `SimpleGraph (Fin n)`,
`SimpleGraph.chromaticNumber`, and native `equitableChromaticNumber` for *Sharp Concentration of
the Chromatic Number of Random Graphs up to the Lottery Onset `p = 2 / ln n`*:

- **Foundations & Theorem 1.3 (Breakdown Above `2 / ln n`):**
  - `ChiGnpE2E.GraphProb`, `ChiGnpE2E.ColoringBridge`, `ChiGnpE2E.Theorem13Start`,
    `ChiGnpE2E.Asymptotics`, `ChiGnpE2E.TiltedLocalCLT`, `ChiGnpE2E.Theorem13EndToEnd`,
    `ChiGnpE2E.Theorem13Complete`: exact `G(n, p)` / `G(n, m)` finite probability spaces,
    Harris–FKG inequality, Fourier local CLT for tilted color-class PMFs, and all four parts
    of Theorem 1.3 (polynomial chromatic-number separation, exponential second-moment failure
    for any constant-fraction coloring family in both `G(n, p)` and `G(n, m)`, sharp class-size
    phase transition at `c = 2`, and truncated second-moment blowup for `c > 4` and along
    lower-density `2 - 4 / c` subsequences for `2 < c ≤ 4`).
- **Engines 1 & 2 and Theorem 1.1(a) (Explicit Two-Point Concentration):**
  - `ChiGnpE2E.Engine1EquitableSecondMoment`, `ChiGnpE2E.OverlapLandscape`,
    `ChiGnpE2E.TameMassAndEngine2`, `ChiGnpE2E.Engine2Asymptotics`,
    `ChiGnpE2E.RegionIIAsymptotics`, `ChiGnpE2E.RegionIIIAndMainEngine2`,
    `ChiGnpE2E.Engine1DoobDP`, `ChiGnpE2E.Engine1DoobRecursion`, `ChiGnpE2E.Engine1MajorArc`,
    `ChiGnpE2E.Engine1MajorArcCore`, `ChiGnpE2E.Engine1MajorArcShift`,
    `ChiGnpE2E.Engine1MajorArcRatio`, `ChiGnpE2E.Engine1RowStep`, `ChiGnpE2E.Engine1BackwardDP`,
    `ChiGnpE2E.Engine1ThresholdAndRegionI`, `ChiGnpE2E.Engine1RegionII`,
    `ChiGnpE2E.Engine1RegionIII`, `ChiGnpE2E.MainTheorem11`:
    unconditional uniform-window second-moment closure across
    `n^{-2/3} (log n)^2 ≤ p(n) ≤ (2 - ε) / log n`, common-center two-point concentration for
    both `G(n, p)` and `G(n, m)`, fixed-`m` tame LLN, and quiet-planting TV contiguity.
- **Theorem 1.4 (Equitable Chromatic Number) & Theorems 1.1(b)–(c) (A.E. One-Point Concentration):**
  - `ChiGnpE2E.GenericSecondMoment`, `ChiGnpE2E.Theorem14Equitable`,
    `ChiGnpE2E.Theorem14StepAndMultistep`, `ChiGnpE2E.Theorem14EquitableMain`,
    `ChiGnpE2E.Theorem11bAnd14bGnm`, `ChiGnpE2E.Theorem11cAnd14bGnp`,
    `ChiGnpE2E.Theorem11cAnd14bGnpExt`:
    equitable two-point concentration (`Theorem 1.4(a)`), explicit `χ_eq - χ` separation
    (`Theorem 1.4(c)`), quantitative `O(1 / log n)` almost-everywhere one-point concentration
    in `G(n, m)` (`Theorems 1.1(b), 1.4(b)`), and smooth-density almost-everywhere one-point
    concentration in `G(n, p)` for `n^{-β}` and `c / (log n)^α` (`Theorems 1.1(c), 1.4(b)`).
- **Theorem 1.5 (Counting Laws, Log-Normal CLT, and Sharp Quiet Planting):**
  - `ChiGnpE2E.Theorem15Part1LLNAndCLT`, `ChiGnpE2E.Theorem15Part2QuietPlanting`:
    uniform-`M` LLN across `Z_tame, Z_surj, Z_all, Y_all, Z_eq`, conditional `G(n, p)` LLN,
    Gaussian Log-Normal CLT against native `stdNormalCDF` and unconditional `G(n, p)` LLN failure
    (`Theorem 1.5(1)`), plus uniform-`M` all/joint/equitable quiet planting with sharp IT
    converse, uniform-prior failure, and `G(n, p)` naive-planting failure vs. edge-density-matched
    quiet planting (`Theorem 1.5(2)`).
-/
