module

public import AlphaWallBreaker.AvoidanceAndTaylor
public import AlphaWallBreaker.TiltAndConcavity
public import AlphaWallBreaker.AnnealedCancellation
public import AlphaWallBreaker.SwitchingAndRigidity
public import AlphaWallBreaker.ScaleHierarchyAndCLT

/-!
# Concentration, Gaussian Limit Laws, and Non-Concentration of the Independence Number of G(n, m) and G(n, p) Below m = n^{5/4}

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Root module importing all five finite combinatorial, algebraic, and real-analytic proof-engine
pillars of the companion manuscript:
1. `AlphaWallBreaker.AvoidanceAndTaylor`: exact finite alternating Taylor remainder theorems for
   `ln(1 + x)` (`|ln(1 + x) - (x - x^2/2 + x^3/3 - x^4/4)| ≤ x^5 / 5`) and `1 / (1 + x)` on `x ≥ 0`
   (Lemma 3.3(3), Steps 2 & 4), exact all-orders matching avoidance identity
   `S(τ, τ, π, π; τ, π) = 1`, weight factorization `w_PP w_UU = w_PU^2`, zero heterogeneous
   gradient, pure-bilinear Hessian with `∂²S / ∂p_u ∂p_v < 0` (Lemma 4.4), exact half-edge
   avoidance potential vanishing `Φ(ctr) = 0` and strict `β`-concavity (Lemma 4.5), and ten-piece
   simplicity `a^2`-cancellation (Lemma 4.9).
2. `AlphaWallBreaker.TiltAndConcavity`: exact avoidance linear slopes `∂_{D_T} f_av = -θ_T*` and
   `∂_{D_P} f_av = -θ_P*`, exact trinomial and coverage-saddle stationarity (Lemma 2.4(1), §3.1),
   exact closed-form Hessian with `1/(4m)` Taylor quadratic coefficients and Young absorption
   (Lemma 3.2(4)), all four `(gD)` Bernstein exponent dominance margins (`6.06 > 5`, `4.96 > 4.5`,
   `6.06 > 5`, `3.17 > 3`), and strict concavity on `[1, r_C]` of the one-variable model
   `psiSmModel` (with `r_eff` held fixed) for `Ψ_sm(r)` with `O(1/r + 1/L^2)` curvature and `+∞`
   blowup as `r → 0⁺` (Lemma 3.2(5)).
3. `AlphaWallBreaker.AnnealedCancellation`: algebraic cancellations and Poisson large-deviation
   bounds underlying Lemma 3.3(3) and §3.1 — exact trial-point evaluation at `α₀ = ρ / (1 + ρ)`,
   `θ₀ = -ln(1 - ρ)` including the exact `-d̄ ρ^5 + d̄ ρ^5 = 0` fifth-order cancellation and
   exact conversion `(1/4) ρ^6 n d̄^2 = (1/2) (ln(n/k) + 2)^2 σ₂^2`, exact fourth-cumulant
   identity `S_4 - 3 S_2^2 / n`, and exact unified completion-of-squares cancellation of
   `±(1/2) n a κ̄^2`, `± 2 r^2 a / n`, and `± 2 r a κ̄` plus two-sided Poisson large-deviation
   quadratic profile bounds.
4. `AlphaWallBreaker.SwitchingAndRigidity`: exact finite-set bipartite and switching double-counting
   identities (Lemmas 2.2(1), 3.2(2)), complete deterministic rigidity **(R1)**–**(R3)** and proof
   that `u = |T₁ \ T₂| = 1` is deterministically impossible (Lemma 4.1), exact `(u / a)^a ≤ exp(u / e)`
   and Type (V) `81/4` witness bounds (Proposition 4.2), and exact Cauchy–Schwarz matching-sum
   reduction `∑_{e ∈ M₁} |δ(u_e) δ(v_e)| ≤ (1/2) ∑_{v ∈ P₁} δ(v)^2` (Lemma 4.7(2)).
5. `AlphaWallBreaker.ScaleHierarchyAndCLT`: exact exponent hierarchy proving simultaneous strict
   negativity of all seven downstream error exponents across `6/5 < η < 4/3`, polylogarithmic
   vanishing `(ln x)^k x^γ → 0`, Conjecture 15 refutation gap `(η - 1)/2 > 1/10` on `6/5 < η < 5/4`,
   critical scale `√2 / (16 c^2)` at `m = c n^{5/4} ln n`, standard normal PDF normalization from
   Mathlib's `integral_gaussian`, exact anti-concentration maximization
   `Φ((a + 2)/σ) - Φ(a/σ) ≤ Φ(1/σ) - Φ(-1/σ) < 1`, and strict vanishing `Φ(1/σ) - Φ(-1/σ) → 0`
   as `σ → ∞`.
-/
