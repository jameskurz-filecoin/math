module

public import StsCounting.SwitchLaplacian
public import StsCounting.AugmentingPathReversibility
public import StsCounting.ResidueBalancing
public import StsCounting.SubPackingAndMarginals
public import StsCounting.MatchingEntropyAndTilt

/-!
# Root Library for Paper 16: Counting Steiner Triple Systems to Near-Linear Logarithmic Precision

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Re-exports all five verified core pillars of the finite combinatorial, algebraic,
linear-algebraic, and real-integral backbone of Paper 16:

1. `StsCounting.SwitchLaplacian`: alternating-path two-endpoint switch involution, exact
   two-endpoint Laplacian identity (`F - F ∘ s`), exact double-count Laplacian sum
   `2 g^T 𝒟 A = 2(Y - c̄ ∑ A)`, and exact global square bound `4 ∑_{e ~ f} (g_e - g_f)^2 (A_e + A_f)`.
2. `StsCounting.AugmentingPathReversibility`: exact weighted augmenting-path reversibility
   identity `∏_{added} W = (f_{start} f_{end} / h) ∏_{removed} W`, exact edge-disjoint invariance
   of `G = A_{-x} + P`, and exact forward-to-reverse main-term ratio identity.
3. `StsCounting.ResidueBalancing`: admissible residue arithmetic (`n, h ≡ 1, 3 mod 6`), evenness of
   `N = n - h`, exact integrality of `I = N(N - 1 - h)/6`, exact block-count conservation
   `b = I + Nh/2 + h(h - 1)/6`, leave-degree parity `d_v ≡ h (mod 2)`, and balancing excess-deficit
   conservation.
4. `StsCounting.SubPackingAndMarginals`: sharp sub-packing upper inequality
   `a_i C(i, r) ≤ a_{i₀} C(N_3, r)`, exact marginal equivalence
   `q - ρ^3 = (1 - t - ρ)(u^3/t + u^2 + uρ + ρ^2)`, and the `z = 1` saddle-point identity.
5. `StsCounting.MatchingEntropyAndTilt`: exact 8-term entropy cancellation (`= 0`), exact graph
   Taylor-grouping identity, exact real integrals `(n(n-1)/2) ∫_0^1 p^2(log(np^3) - 1) dp = b(log n - 2)`
   and Kahn–Lovász baseline integral `∫_{n^{-1/3}}^1 log(np^3)/(4p) dp = (1/24)(log n)^2`,
   complex bilinear tilt identity `w^T Γ w = (w - h̄)^T Γ (w - h̄)`, real-eigenbasis conjugation
   nullity, and near/far modulus bounds.
-/
