module

public import ChiGnpUnified.DoobCumulants
public import ChiGnpUnified.LogConcavityAndFourier
public import ChiGnpUnified.BreakdownAndMultiGiant
public import ChiGnpUnified.HarvestEngines
public import ChiGnpUnified.EnvelopeAndSwitching
public import ChiGnpUnified.KWCumulantsAndLandscape

/-!
# Unified Core Analytic, Probabilistic, and Combinatorial Engines for `χ(G(n, p))` and `χ(G(n, m))`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Root module importing all six core-engine modules (`DoobCumulants`, `LogConcavityAndFourier`,
`BreakdownAndMultiGiant`, `HarvestEngines`, `EnvelopeAndSwitching`, and `KWCumulantsAndLandscape`),
verified in Lean 4.37.0 with zero `sorry`, zero warnings (`lake build --wfail`), `module`
headers on every file, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
