module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Pillar 4: Sub-Packing Upper Inequality & Exact Marginal Equivalence

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the finite combinatorial counting inequality and exact marginal/Gibbs identities
underpinning Theorem 3 and Section 7 of Paper 16:

1. **Sub-packing upper inequality** (`sub_packing_upper_inequality`):
   For any finite ground set `T` (e.g. all `N_3 = C(n, 3)` triples) and any downward-closed
   family `F ⊆ powerset T` (e.g. partial Steiner triple systems), letting `a_k` be the number
   of `k`-element sets in `F` and `r = i - i₀` (`i₀ ≤ i`), double counting pairs `(P, Q)` with
   `P ∈ F_i`, `Q ∈ F_{i₀}`, `Q ⊆ P` yields
   `a_i * Nat.choose i r ≤ a_{i₀} * Nat.choose (T.card - i₀) r ≤ a_{i₀} * Nat.choose T.card r`.
   This completely eliminates any dependence on an unverified last-level bound when deriving
   Theorem 3 and the middle-range vacancy estimate `(R)`.
2. **Exact marginal equivalence** (`marginal_sign_equivalence_identity` and
   `marginal_sign_iff`): with `u = 1 - t`, `q = (1 - ρ) * u^3 / t`, and `Δ = u - ρ`,
   `q - ρ^3 = (1 - t - ρ) * (u^3 / t + u^2 + u * ρ + ρ^2)`, so on `0 < t < 1, 0 ≤ ρ ≤ 1`,
   `q ≥ ρ^3 ↔ ρ ≤ 1 - t` and `q > ρ^3 ↔ ρ < 1 - t`.
3. **Unrestricted partial triple systems (`z = 1`) saddle identity**
   (`partial_sts_saddle_value`): at the unique root `u ∈ (0, 1)` of `d * u^3 = 1 - u`, the
   normalized log-entropy objective `(1 - u) * (log d - 2 - log (1 - u)) - 3 * u * log u`
   equals identically `-3 * log u - 2 + 2 * u`.
-/

@[expose] public section

namespace StsCounting

open Finset

/-- Number of `k`-element sets in a family `F` of finite subsets of `α`. -/
def levelCount {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (k : ℕ) : ℕ :=
  (F.filter (fun P => P.card = k)).card

/-- **Sharp sub-packing upper inequality**: for any downward-closed family `F` of subsets of a
finite ground set `T`, and any `i₀ ≤ i` with `r = i - i₀`,
`levelCount F i * Nat.choose i r ≤ levelCount F i₀ * Nat.choose (T.card - i₀) r`. -/
theorem sub_packing_upper_inequality_sharp {α : Type*} [DecidableEq α]
    (T : Finset α) (F : Finset (Finset α))
    (hSub : ∀ P ∈ F, P ⊆ T)
    (hDown : ∀ P ∈ F, ∀ Q, Q ⊆ P → Q ∈ F)
    (i₀ i : ℕ) (hle : i₀ ≤ i) :
    levelCount F i * Nat.choose i (i - i₀) ≤
      levelCount F i₀ * Nat.choose (T.card - i₀) (i - i₀) := by
  let Fi := F.filter (fun P => P.card = i)
  let Fi0 := F.filter (fun Q => Q.card = i₀)
  let pairs := (Fi ×ˢ Fi0).filter (fun PQ => PQ.2 ⊆ PQ.1)
  have hLHS : pairs.card = Fi.card * Nat.choose i (i - i₀) := by
    have hbi : pairs.card = ∑ P ∈ Fi, (Fi0.filter (fun Q => Q ⊆ P)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.card_filter]
    rw [hbi]
    have hconst : ∀ P ∈ Fi, (Fi0.filter (fun Q => Q ⊆ P)).card = Nat.choose i (i - i₀) := by
      intro P hP
      have hPF : P ∈ F := (Finset.mem_filter.mp hP).1
      have hPcard : P.card = i := (Finset.mem_filter.mp hP).2
      have heq : Fi0.filter (fun Q => Q ⊆ P) = P.powersetCard i₀ := by
        ext Q
        simp only [Fi0, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, hQc⟩, hQP⟩
          exact ⟨hQP, hQc⟩
        · rintro ⟨hQP, hQc⟩
          exact ⟨⟨hDown P hPF Q hQP, hQc⟩, hQP⟩
      rw [heq, Finset.card_powersetCard, hPcard, Nat.choose_symm hle]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hRHS : pairs.card ≤ Fi0.card * Nat.choose (T.card - i₀) (i - i₀) := by
    have hbi : pairs.card = ∑ Q ∈ Fi0, (Fi.filter (fun P => Q ⊆ P)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [Finset.card_filter]
    rw [hbi]
    have hbound : ∀ Q ∈ Fi0, (Fi.filter (fun P => Q ⊆ P)).card ≤ Nat.choose (T.card - i₀) (i - i₀) := by
      intro Q hQ
      have hQF : Q ∈ F := (Finset.mem_filter.mp hQ).1
      have hQcard : Q.card = i₀ := (Finset.mem_filter.mp hQ).2
      have hQT : Q ⊆ T := hSub Q hQF
      have hcard_sdiff : (T \ Q).card = T.card - i₀ := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQT, hQcard]
      rw [← hcard_sdiff, ← Finset.card_powersetCard]
      refine Finset.card_le_card_of_injOn (fun P => P \ Q) ?_ ?_
      · intro P hP
        have hP' : P ∈ Fi.filter (fun P => Q ⊆ P) := hP
        rcases Finset.mem_filter.mp hP' with ⟨hPFi, hQP⟩
        rcases Finset.mem_filter.mp hPFi with ⟨hPF, hPcard⟩
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (hSub P hPF) (Subset.refl Q), ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQP, hPcard, hQcard]
      · intro P₁ hP₁ P₂ hP₂ heq
        have hQP₁ : Q ⊆ P₁ := (Finset.mem_filter.mp hP₁).2
        have hQP₂ : Q ⊆ P₂ := (Finset.mem_filter.mp hP₂).2
        have h1 : P₁ = (P₁ \ Q) ∪ Q := (Finset.sdiff_union_of_subset hQP₁).symm
        have h2 : P₂ = (P₂ \ Q) ∪ Q := (Finset.sdiff_union_of_subset hQP₂).symm
        have heq' : P₁ \ Q = P₂ \ Q := heq
        rw [h1, h2, heq']
    calc ∑ Q ∈ Fi0, (Fi.filter (fun P => Q ⊆ P)).card
        ≤ ∑ _Q ∈ Fi0, Nat.choose (T.card - i₀) (i - i₀) := Finset.sum_le_sum hbound
      _ = Fi0.card * Nat.choose (T.card - i₀) (i - i₀) := by rw [Finset.sum_const, smul_eq_mul]
  calc levelCount F i * Nat.choose i (i - i₀)
      = pairs.card := hLHS.symm
    _ ≤ levelCount F i₀ * Nat.choose (T.card - i₀) (i - i₀) := hRHS

/-- **Sub-packing upper inequality (stated with `N_3 = T.card`)**:
`a_i * C(i, i - i₀) ≤ a_{i₀} * C(N_3, i - i₀)`. -/
theorem sub_packing_upper_inequality {α : Type*} [DecidableEq α]
    (T : Finset α) (F : Finset (Finset α))
    (hSub : ∀ P ∈ F, P ⊆ T)
    (hDown : ∀ P ∈ F, ∀ Q, Q ⊆ P → Q ∈ F)
    (i₀ i : ℕ) (hle : i₀ ≤ i) :
    levelCount F i * Nat.choose i (i - i₀) ≤
      levelCount F i₀ * Nat.choose T.card (i - i₀) := by
  calc levelCount F i * Nat.choose i (i - i₀)
      ≤ levelCount F i₀ * Nat.choose (T.card - i₀) (i - i₀) :=
        sub_packing_upper_inequality_sharp T F hSub hDown i₀ i hle
    _ ≤ levelCount F i₀ * Nat.choose T.card (i - i₀) :=
        Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le T.card i₀))

/-- **Exact marginal equivalence identity**: with `u = 1 - t` and `q = (1 - ρ) * u^3 / t`,
`q - ρ^3 = (1 - t - ρ) * (u^3 / t + u^2 + u * ρ + ρ^2)`. -/
theorem marginal_sign_equivalence_identity (t ρ : ℝ) (ht : t ≠ 0) :
    let u := 1 - t
    let q := (1 - ρ) * u ^ 3 / t
    q - ρ ^ 3 = (1 - t - ρ) * (u ^ 3 / t + u ^ 2 + u * ρ + ρ ^ 2) := by
  intro u q
  dsimp only [u, q]
  field_simp [ht]
  ring

/-- Sign equivalence on `0 < t < 1` and `0 ≤ ρ`: `q ≥ ρ^3 ↔ ρ ≤ 1 - t`. -/
theorem marginal_sign_iff (t ρ : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hρ : 0 ≤ ρ) :
    let u := 1 - t
    let q := (1 - ρ) * u ^ 3 / t
    q ≥ ρ ^ 3 ↔ ρ ≤ 1 - t := by
  intro u q
  have htne : t ≠ 0 := ne_of_gt ht0
  have hu : 0 < u := by dsimp [u]; linarith
  have hfac : 0 < u ^ 3 / t + u ^ 2 + u * ρ + ρ ^ 2 := by
    have h1 : 0 < u ^ 3 / t := div_pos (pow_pos hu 3) ht0
    have h2 : 0 ≤ u ^ 2 := sq_nonneg u
    have h3 : 0 ≤ u * ρ := mul_nonneg (le_of_lt hu) hρ
    have h4 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    linarith
  have hid := marginal_sign_equivalence_identity t ρ htne
  constructor
  · intro hq
    have hprod : 0 ≤ (1 - t - ρ) * (u ^ 3 / t + u ^ 2 + u * ρ + ρ ^ 2) := by
      dsimp only [u, q] at hq hid ⊢; linarith
    have hdiff : 0 ≤ 1 - t - ρ := nonneg_of_mul_nonneg_left hprod hfac
    linarith
  · intro hle
    have hdiff : 0 ≤ 1 - t - ρ := by linarith
    have hprod : 0 ≤ (1 - t - ρ) * (u ^ 3 / t + u ^ 2 + u * ρ + ρ ^ 2) :=
      mul_nonneg hdiff (le_of_lt hfac)
    dsimp only [u, q] at hid ⊢
    linarith

/-- **Saddle-point value identity for unrestricted partial triple systems (`z = 1`)**:
for any `d > 0` and `u > 0` solving `d * u^3 = 1 - u`,
`(1 - u) * (log d - 2 - log (1 - u)) - 3 * u * log u = -3 * log u - 2 + 2 * u`. -/
theorem partial_sts_saddle_value (d u : ℝ) (hd : 0 < d) (hu0 : 0 < u)
    (hsaddle : d * u ^ 3 = 1 - u) :
    (1 - u) * (Real.log d - 2 - Real.log (1 - u)) - 3 * u * Real.log u =
      -3 * Real.log u - 2 + 2 * u := by
  have hlog : Real.log (1 - u) = Real.log d + 3 * Real.log u := by
    rw [← hsaddle, Real.log_mul (ne_of_gt hd) (ne_of_gt (pow_pos hu0 3)), Real.log_pow]
    ring
  rw [hlog]
  ring

end StsCounting
