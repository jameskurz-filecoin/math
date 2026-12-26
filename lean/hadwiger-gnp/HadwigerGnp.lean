module

public import HadwigerGnp.BlockNegativeAssociation
public import HadwigerGnp.DecouplingAndPivotal
public import HadwigerGnp.NonEquitableDeficit
public import HadwigerGnp.V1PolynomialAndC2
public import HadwigerGnp.RegimeBAndGaussianScale

/-!
# Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number of Dense Random Graphs

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Root module importing all five finite combinatorial, probabilistic, and real-analytic proof-engine
pillars of the companion paper:
1. `HadwigerGnp.BlockNegativeAssociation`: exact block-conditioned negative association on
   `Fin k → Bool` (Lemma 3.1(1)), Joag-Dev–Proschan Property P7 on finite products, multi-block
   product upper bound (eq. (3.1)), exact single-block marginal factor (eq. (3.2)), and eq. (5.2)
   log-ratio bound with the `(b_r^{d(e,f)} - 1)` covariance factor.
2. `HadwigerGnp.DecouplingAndPivotal`: connectivity–adjacency overlap and deficit bounds plus
   Cauchy–Schwarz exponential decoupling (Lemma 3.2, eq. (3.3)), exact pivotal-edge double-counting
   identity over `Finset.powersetCard` (Lemma 3.3(1), eq. (3.4)), deterministic edge-count domination,
   universal tilted upper bound (Lemma 3.3(4)), and first-moment extension principle (Lemma 3.4).
3. `HadwigerGnp.NonEquitableDeficit`: exact non-equitable deficit identity `k_{s₀} + D_- = m₀ + D_+`
   (eq. (4.1)), Case II lower bound `k_{s₁} ≥ m₁ - 2 D_+` (eq. (4.2)) and `D_+ < m₁ / 3 → k_{s₁} ≥ m₁ / 3`,
   Case I small-block pigeonhole bound, and Lemma 5.2 deterministic pair-overlap gap
   `d(e, f) ≤ s₀^2 - s₀` (all three parts).
4. `HadwigerGnp.V1PolynomialAndC2`: exact `V₁` polynomial factorization and non-positivity
   `-(1/2) x (1 - x) (4 - x - x^2) ≤ 0` on `[0, 1]` (eq. (5.4)), Section 6.4 exact algebraic
   double-cancellation identities (including the exact `-(n₁^2 (s₁ - 1)^2) / (2 a_i^2) q_i^2`
   orthogonal covariance leading term), and Section 6.4, step (i) deterministic pivotal-vertex bounds
   `P_i^{out} ≤ (2 - x₁) m₁` and `1 - g(a + 1) / g(a) ≤ 3 / s₁`.
5. `HadwigerGnp.RegimeBAndGaussianScale`: exact 2D Regime B algebraic identity `G_tot(x₀, x₁) ≤ 0`
   on `[0, 1]^2` and strict negativity on `[0, 1]^2 \ {(0, 0)}` (eqs. (7.4)–(7.6)), exact
   transition-window standard deviation `σ_edge(p; κ) = (1 / (1 + κ)) √(2p / (1 - p))` (eq. (8.2)),
   and the unconditional discrete-Gaussian non-concentration upper bound
   `Φ((x + 2)/σ) - Φ(x/σ) ≤ Φ(1/σ) - Φ(-1/σ) < 1` (Theorem B Corollary).
-/
