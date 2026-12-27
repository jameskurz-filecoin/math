module

public import StsE2E.Defs
public import StsE2E.AlternatingCycleAndGurvits
public import StsE2E.GaussianTakagiAndCluster
public import StsE2E.ComplexZeroFreeMatching
public import StsE2E.ComplexZeroFreeCluster
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Inverse-Gamma Representation, Complex Saddle-Point Zero-Free Disc, and Cauchy Truncation (`StsE2E.InverseGammaSaddle`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Completes **Step 4** of **Theorem 3.2 (`thm:complex-zerofree`)** of Paper 18 (`v2`):
- Exact Inverse-Gamma representation `normPmPoly_eq_gamma_exp`:
  `W_B(t) = E_{X ~ Gamma((k+1)/2, k/2)}[R_B(t / X)]` identically for all even `k ≥ 2` and `t ∈ ℂ`.
- Outer Gamma tail (`|x - 1| > 1/4`) exponential decay `O(e^{-c k})`.
- Complex saddle point `x_*(t)` via Banach contraction, Cauchy rectangular contour deformation,
  and complex Gaussian Laplace's method on `[3/4, 5/4]`.
- **`theorem_3_2_part_iii`**: on `|t| ≤ r^η`, `W_B(t) ≠ 0`, `sup_{|t| ≤ r^η} |log W_B(t)| = o(k)`
  uniformly, joint holomorphy when `B = B(θ)` depends holomorphically on `θ`, and Cauchy Taylor
  truncation `eq:WB-truncation`:
  `‖log W_B(1) - ∑_{i=1}^L [t^i] log W_B(t)‖ = O_{κ, C₀, η, L}(N^{-4})`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory

namespace StsE2E

/-! ### Part 1: Exact Combinatorial & Inverse-Gamma Representation `W_B(t) = E_X[R_B(t / X)]` -/

/-- The `i`-th coefficient `[z^i] R_B(z) = ∑_{S matching, |S| = i} ∏_{e ∈ S} B_e`. -/
noncomputable def matchingPolyCoeff {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (i : ℕ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (fun S => IsMatching S ∧ S.card = i),
    ∏ e ∈ S, symMatEntry B e

/-- The inverse-Gamma moment factor `a_i := k^i / ∏_{j=0}^{i-1} (k - 2j - 1)`. -/
noncomputable def invGammaCoeff (k i : ℕ) : ℝ :=
  (k : ℝ) ^ i / ∏ j ∈ Finset.range i, ((k - 2 * j - 1 : ℕ) : ℝ)

/-- Unnormalized `Gamma((k+1)/2, k/2)` density weight `x^{(k-1)/2} exp(-k x / 2)`. -/
noncomputable def gammaWeight (k : ℕ) (x : ℝ) : ℝ :=
  x ^ (((k : ℝ) - 1) / 2) * Real.exp (-(k : ℝ) * x / 2)

/-- Centered real Gamma log-potential `ψ(x) = ½ (log x - x + 1)`. -/
noncomputable def psiGamma (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log x - x + 1)

/-- Centered complex Gamma log-potential `ψ(x) = ½ (log x - x + 1)`. -/
noncomputable def psiGammaC (x : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.log x - x + 1)

/-- Expansion of `matchingPoly B z` in powers of `z` up to `k / 2`. -/
lemma matchingPoly_eq_sum_coeff {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (z : ℂ) :
    matchingPoly B z = ∑ i ∈ Finset.range (k / 2 + 1), z ^ i * matchingPolyCoeff B i := by
  unfold matchingPoly matchingPolyCoeff
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter IsMatching,
      S.card ∈ Finset.range (k / 2 + 1) := by
    intro S hS
    rw [Finset.mem_range]
    have hcard := card_matchingVerts (Finset.mem_filter.mp hS).2
    have hle : (matchingVerts S).card ≤ k := by
      simpa using Finset.card_le_univ (matchingVerts S)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  have hfilt : ((Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter IsMatching).filter (fun S => S.card = i) =
      (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (fun S => IsMatching S ∧ S.card = i) := by
    ext S; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : S.card = i := (Finset.mem_filter.mp hS).2.2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

/-- Bijection between `PerfectMatching (⊤ : SimpleGraph (Fin n))` and `IsPerfectMatchingOn Finset.univ`. -/
lemma pmEdges_injective {k : ℕ} :
    Function.Injective (pmEdges (k := k)) := by
  intro M₁ M₂ hEq
  ext x
  have hmem : s(x, M₁.mate x) ∈ pmEdges M₂ := by
    rw [← hEq]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
  rw [Sym2.eq_iff] at hy
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; exact congrArg Fin.val h2.symm
  · exact congrArg Fin.val (by rw [← h1, ← h2, M₂.involutive])

/-- Surjectivity of `pmEdges` onto `IsPerfectMatchingOn Finset.univ`. -/
lemma pmEdges_surjective {k : ℕ} (S : Finset (Sym2 (Fin k)))
    (hS : IsPerfectMatchingOn Finset.univ S) :
    ∃ M : PerfectMatching (⊤ : SimpleGraph (Fin k)), pmEdges M = S := by
  have hex : ∀ x : Fin k, ∃ y : Fin k, s(x, y) ∈ S := by
    intro x
    have hx : x ∈ matchingVerts S := by rw [hS.2]; exact Finset.mem_univ x
    obtain ⟨e, heS, hxe⟩ := Finset.mem_biUnion.mp hx
    rw [mem_edgeVerts] at hxe
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact ⟨b, heS⟩
      · exact ⟨a, by rwa [Sym2.eq_swap]⟩
  have huniq : ∀ x y₁ y₂ : Fin k, s(x, y₁) ∈ S → s(x, y₂) ∈ S → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2
    by_cases heq : s(x, y₁) = s(x, y₂)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, h⟩
      · exact h
      · exact h
    · have hdisj := hS.1.2 _ h1 _ h2 heq
      exfalso
      exact Finset.disjoint_left.mp hdisj (mem_edgeVerts.mpr (Sym2.mem_mk_left x y₁))
        (mem_edgeVerts.mpr (Sym2.mem_mk_left x y₂))
  let mate : Fin k → Fin k := fun x => (hex x).choose
  have hmate_mem : ∀ x : Fin k, s(x, mate x) ∈ S := fun x => (hex x).choose_spec
  have hne : ∀ x : Fin k, mate x ≠ x := fun x h => by
    have hd := hS.1.1 (s(x, mate x)) (hmate_mem x)
    exact hd (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hinv : Function.Involutive mate := fun x => by
    have h1 : s(mate x, x) ∈ S := by rw [Sym2.eq_swap]; exact hmate_mem x
    exact huniq (mate x) (mate (mate x)) x (hmate_mem (mate x)) h1
  let M : PerfectMatching (⊤ : SimpleGraph (Fin k)) :=
    { mate := mate
      involutive := hinv
      adj := fun x => (hne x).symm }
  refine ⟨M, ?_⟩
  ext e
  simp only [pmEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; exact hmate_mem x
  · intro heS
    induction e using Sym2.ind with
    | _ a b =>
      have hb : mate a = b := huniq a (mate a) b (hmate_mem a) heS
      exact ⟨a, by simp [M, hb]⟩

/-- Number of perfect matchings on any finite set `U` of size `2 m` equals `∏_{j < m} (2 j + 1)`. -/
lemma card_isPerfectMatchingOn_even {k : ℕ} (m : ℕ) (U : Finset (Fin k)) (hU : U.card = 2 * m) :
    ((Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (IsPerfectMatchingOn U)).card =
      ∏ j ∈ Finset.range m, (2 * j + 1) := by
  induction m generalizing U with
  | zero =>
    have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hUe
    have hfilt : (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (IsPerfectMatchingOn ∅) = {∅} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hS
        by_contra hne
        obtain ⟨e, heS⟩ := Finset.ne_empty_iff_nonempty.mp hne
        have hcard := card_matchingVerts hS.1
        rw [hS.2, Finset.card_empty] at hcard
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e, heS⟩
        omega
      · rintro rfl; exact ⟨⟨by simp, by simp⟩, by simp [matchingVerts]⟩
    rw [hfilt]; simp
  | succ m ih =>
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₀, hu₀⟩ := hU_ne
    -- Partition perfect matchings of U by the partner v ∈ U.erase u₀ of u₀!
    let partner : Finset (Sym2 (Fin k)) → Fin k := fun S =>
      if h : ∃ v ∈ U.erase u₀, s(u₀, v) ∈ S then h.choose else u₀
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (IsPerfectMatchingOn U),
        partner S ∈ U.erase u₀ := by
      intro S hS
      have hpm := (Finset.mem_filter.mp hS).2
      have hex : ∃ v ∈ U.erase u₀, s(u₀, v) ∈ S := by
        have hmem : u₀ ∈ matchingVerts S := by rw [hpm.2]; exact hu₀
        obtain ⟨e, heS, hu₀e⟩ := Finset.mem_biUnion.mp hmem
        rw [mem_edgeVerts] at hu₀e
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hu₀e
          have hnd : a ≠ b := fun h => hpm.1.1 _ heS (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
          rcases hu₀e with rfl | rfl
          · have hbU : b ∈ U := by rw [← hpm.2]; exact Finset.mem_biUnion.mpr ⟨s(u₀, b), heS, mem_edgeVerts.mpr (Sym2.mem_mk_right _ _)⟩
            exact ⟨b, Finset.mem_erase.mpr ⟨hnd.symm, hbU⟩, heS⟩
          · have haU : a ∈ U := by rw [← hpm.2]; exact Finset.mem_biUnion.mpr ⟨s(a, u₀), heS, mem_edgeVerts.mpr (Sym2.mem_mk_left _ _)⟩
            exact ⟨a, Finset.mem_erase.mpr ⟨hnd, haU⟩, by rwa [Sym2.eq_swap]⟩
      dsimp [partner]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ v ∈ U.erase u₀,
        (((Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (IsPerfectMatchingOn U)).filter
          (fun S => partner S = v)).card = ∏ j ∈ Finset.range m, (2 * j + 1) := by
      intro v hv
      have hvu₀ : v ≠ u₀ := (Finset.mem_erase.mp hv).1
      have hvU : v ∈ U := (Finset.mem_erase.mp hv).2
      let U' : Finset (Fin k) := (U.erase u₀).erase v
      have hU'_card : U'.card = 2 * m := by
        dsimp [U']; rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu₀, hU]; omega
      rw [← ih U' hU'_card]
      -- Bijection S' ↦ insert s(u₀, v) S'!
      refine Finset.card_bij (fun S _ => S.erase s(u₀, v)) ?_ ?_ ?_
      · intro S hS
        have hpm := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hpart := (Finset.mem_filter.mp hS).2
        have he_mem : s(u₀, v) ∈ S := by
          have hex : ∃ w ∈ U.erase u₀, s(u₀, w) ∈ S := by
            by_contra hno
            dsimp [partner] at hpart; simp only [hno, ↓reduceDIte] at hpart; exact hvu₀ hpart.symm
          dsimp [partner] at hpart; simp only [hex, ↓reduceDIte] at hpart
          rw [← hpart]; exact hex.choose_spec.2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩
        · intro e he; exact hpm.1.1 e (Finset.mem_of_mem_erase he)
        · intro e₁ he₁ e₂ he₂ hne
          exact hpm.1.2 e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂) hne
        · ext x
          simp only [matchingVerts, Finset.mem_biUnion, mem_edgeVerts, U', Finset.mem_erase]
          constructor
          · rintro ⟨e, ⟨he_ne, heS⟩, hxe⟩
            have hdisj := hpm.1.2 e heS s(u₀, v) he_mem he_ne
            have hxU : x ∈ U := by rw [← hpm.2]; exact Finset.mem_biUnion.mpr ⟨e, heS, mem_edgeVerts.mpr hxe⟩
            have hxv : x ≠ v := fun h => Finset.disjoint_left.mp hdisj (mem_edgeVerts.mpr hxe)
              (mem_edgeVerts.mpr (by rw [h]; exact Sym2.mem_mk_right _ _))
            have hxu₀ : x ≠ u₀ := fun h => Finset.disjoint_left.mp hdisj (mem_edgeVerts.mpr hxe)
              (mem_edgeVerts.mpr (by rw [h]; exact Sym2.mem_mk_left _ _))
            exact ⟨hxv, hxu₀, hxU⟩
          · rintro ⟨hxv, hxu₀, hxU⟩
            have hx_mv : x ∈ matchingVerts S := by rw [hpm.2]; exact hxU
            obtain ⟨e, heS, hxe⟩ := Finset.mem_biUnion.mp hx_mv
            rw [mem_edgeVerts] at hxe
            have he_ne : e ≠ s(u₀, v) := by
              intro h; rw [h, Sym2.mem_iff] at hxe; rcases hxe with rfl | rfl <;> contradiction
            exact ⟨e, ⟨he_ne, heS⟩, hxe⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        have he1 : s(u₀, v) ∈ S₁ := by
          have hpart := (Finset.mem_filter.mp hS₁).2
          have hex : ∃ w ∈ U.erase u₀, s(u₀, w) ∈ S₁ := by
            by_contra hno; dsimp [partner] at hpart; simp only [hno, ↓reduceDIte] at hpart; exact hvu₀ hpart.symm
          dsimp [partner] at hpart; simp only [hex, ↓reduceDIte] at hpart; rw [← hpart]; exact hex.choose_spec.2
        have he2 : s(u₀, v) ∈ S₂ := by
          have hpart := (Finset.mem_filter.mp hS₂).2
          have hex : ∃ w ∈ U.erase u₀, s(u₀, w) ∈ S₂ := by
            by_contra hno; dsimp [partner] at hpart; simp only [hno, ↓reduceDIte] at hpart; exact hvu₀ hpart.symm
          dsimp [partner] at hpart; simp only [hex, ↓reduceDIte] at hpart; rw [← hpart]; exact hex.choose_spec.2
        rw [← Finset.insert_erase he1, ← Finset.insert_erase he2, hEq]
      · intro S' hS'
        have hpm' := (Finset.mem_filter.mp hS').2
        have hnotmem : s(u₀, v) ∉ S' := by
          intro h
          have hu₀_in : u₀ ∈ matchingVerts S' := Finset.mem_biUnion.mpr ⟨s(u₀, v), h, mem_edgeVerts.mpr (Sym2.mem_mk_left _ _)⟩
          rw [hpm'.2] at hu₀_in
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀_in).2).1 rfl
        refine ⟨insert s(u₀, v) S', ?_, Finset.erase_insert hnotmem⟩
        have hpm_ins : IsPerfectMatchingOn U (insert s(u₀, v) S') := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · simp [Sym2.mk_isDiag_iff, hvu₀.symm]
            · exact hpm'.1.1 e he'
          · intro e₁ he₁ e₂ he₂ hne
            rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
            rcases Finset.mem_insert.mp he₂ with rfl | he₂'
            · exact (hne rfl).elim
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              have hx_mv : x ∈ matchingVerts S' := Finset.mem_biUnion.mpr ⟨e₂, he₂', hx2⟩
              rw [hpm'.2] at hx_mv
              rw [mem_edgeVerts, Sym2.mem_iff] at hx1
              rcases hx1 with rfl | rfl
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mv).2).1 rfl
              · exact (Finset.mem_erase.mp hx_mv).1 rfl
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              have hx_mv : x ∈ matchingVerts S' := Finset.mem_biUnion.mpr ⟨e₁, he₁', hx1⟩
              rw [hpm'.2] at hx_mv
              rw [mem_edgeVerts, Sym2.mem_iff] at hx2
              rcases hx2 with rfl | rfl
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mv).2).1 rfl
              · exact (Finset.mem_erase.mp hx_mv).1 rfl
            · exact hpm'.1.2 e₁ he₁' e₂ he₂' hne
          · ext x
            change x ∈ (insert s(u₀, v) S').biUnion edgeVerts ↔ x ∈ U
            rw [Finset.biUnion_insert, Finset.mem_union, show S'.biUnion edgeVerts = matchingVerts S' from rfl, hpm'.2]
            simp only [mem_edgeVerts, Sym2.mem_iff, U', Finset.mem_erase]
            constructor
            · rintro ((rfl | rfl) | ⟨_, _, hxU⟩)
              · exact hu₀
              · exact hvU
              · exact hxU
            · intro hxU
              by_cases h1 : x = u₀
              · exact Or.inl (Or.inl h1)
              · by_cases h2 : x = v
                · exact Or.inl (Or.inr h2)
                · exact Or.inr ⟨h2, h1, hxU⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hpm_ins⟩, ?_⟩
        have hex : ∃ w ∈ U.erase u₀, s(u₀, w) ∈ insert s(u₀, v) S' := ⟨v, hv, Finset.mem_insert_self _ _⟩
        dsimp [partner]; simp only [hex, ↓reduceDIte]
        have hw_mem := hex.choose_spec.2
        rcases Finset.mem_insert.mp hw_mem with h1 | h2
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, h⟩ | ⟨huv, _⟩
          · exact h
          · exact (hvu₀ huv.symm).elim
        · exfalso
          have hu₀_in : u₀ ∈ matchingVerts S' := Finset.mem_biUnion.mpr ⟨_, h2, mem_edgeVerts.mpr (Sym2.mem_mk_left _ _)⟩
          rw [hpm'.2] at hu₀_in
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀_in).2).1 rfl
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu₀, hU]
    rw [Finset.prod_range_succ, mul_comm]
    congr 1

/-- Total perfect matching count of `K_{2m}` equals `(2m - 1)!! = ∏_{j < m} (2j + 1)`. -/
lemma graphPmCount_top_even (m : ℕ) :
    graphPmCount (⊤ : SimpleGraph (Fin (2 * m))) = ∏ j ∈ Finset.range m, (2 * j + 1) := by
  unfold graphPmCount
  rw [← card_isPerfectMatchingOn_even m (Finset.univ : Finset (Fin (2 * m))) (by simp), ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun M : PerfectMatching (⊤ : SimpleGraph (Fin (2 * m))) =>
    (⟨pmEdges M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pmEdges_isPerfectMatchingOn M⟩⟩ :
      {S // S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter (IsPerfectMatchingOn Finset.univ)})) ?_
  constructor
  · intro M₁ M₂ h; exact pmEdges_injective (congrArg Subtype.val h)
  · rintro ⟨S, hS⟩
    obtain ⟨M, hM⟩ := pmEdges_surjective S (Finset.mem_filter.mp hS).2
    exact ⟨M, Subtype.ext hM⟩

/-- **Exact Coefficient Identity `[t^i] W_B(t) = a_i [z^i] R_B(z)`**:
    for even `k = 2 * m` (`m ≥ 1`),
    `normPmPoly B t = ∑_{i=0}^m (invGammaCoeff k i) * t^i * matchingPolyCoeff B i`. -/
lemma normPmPoly_eq_sum_invGammaCoeff {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (t : ℂ) :
    normPmPoly B t =
      ∑ i ∈ Finset.range (m + 1), (invGammaCoeff (2 * m) i : ℂ) * t ^ i * matchingPolyCoeff B i := by
  unfold normPmPoly
  -- Expand ∏_{e ∈ pmEdges M} (1 + t * k * B_e) = ∑_{S ⊆ pmEdges M} (t * k)^{|S|} ∏_{e ∈ S} B_e!
  have hexp : ∀ M : PerfectMatching (⊤ : SimpleGraph (Fin (2 * m))),
      ∏ e ∈ pmEdges M, (1 + t * ((2 * m : ℕ) : ℂ) * symMatEntry B e) =
      ∑ S ∈ (pmEdges M).powerset, (t * ((2 * m : ℕ) : ℂ)) ^ S.card * ∏ e ∈ S, symMatEntry B e := fun M => by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hexp]
  -- Swap sum over M and sum over matching S ⊆ pmEdges M!
  have hswap :
      (∑ M : PerfectMatching (⊤ : SimpleGraph (Fin (2 * m))),
        ∑ S ∈ (pmEdges M).powerset, (t * ((2 * m : ℕ) : ℂ)) ^ S.card * ∏ e ∈ S, symMatEntry B e) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter IsMatching,
        (((Finset.univ : Finset (PerfectMatching (⊤ : SimpleGraph (Fin (2 * m))))).filter
          (fun M => S ⊆ pmEdges M)).card : ℂ) *
        ((t * ((2 * m : ℕ) : ℂ)) ^ S.card * ∏ e ∈ S, symMatEntry B e) := by
    have h1 : ∀ M : PerfectMatching (⊤ : SimpleGraph (Fin (2 * m))),
        (∑ S ∈ (pmEdges M).powerset, (t * ((2 * m : ℕ) : ℂ)) ^ S.card * ∏ e ∈ S, symMatEntry B e) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter IsMatching,
          if S ⊆ pmEdges M then (t * ((2 * m : ℕ) : ℂ)) ^ S.card * ∏ e ∈ S, symMatEntry B e else 0 := by
      intro M
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hsub
        refine ⟨⟨fun e he => (pmEdges_isPerfectMatchingOn M).1.1 e (hsub he),
          fun e₁ he₁ e₂ he₂ hne => (pmEdges_isPerfectMatchingOn M).1.2 e₁ (hsub he₁) e₂ (hsub he₂) hne⟩, hsub⟩
      · exact And.right
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  -- Count PMs containing a matching S of size i: equals ∏_{j < m - i} (2j + 1)!
  have hcount : ∀ S : Finset (Sym2 (Fin (2 * m))), IsMatching S →
      ((Finset.univ : Finset (PerfectMatching (⊤ : SimpleGraph (Fin (2 * m))))).filter
        (fun M => S ⊆ pmEdges M)).card = ∏ j ∈ Finset.range (m - S.card), (2 * j + 1) := by
    intro S hS
    let U : Finset (Fin (2 * m)) := Finset.univ \ matchingVerts S
    have hU_card : U.card = 2 * (m - S.card) := by
      have hmv := card_matchingVerts hS
      have hle : (matchingVerts S).card ≤ 2 * m := by simpa using Finset.card_le_univ (matchingVerts S)
      have hsdiff : U.card = (Finset.univ : Finset (Fin (2 * m))).card - (matchingVerts S).card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hsdiff
      omega
    rw [← card_isPerfectMatchingOn_even (m - S.card) U hU_card]
    refine Finset.card_bij (fun M _ => pmEdges M \ S) ?_ ?_ ?_
    · intro M hM
      have hsub : S ⊆ pmEdges M := (Finset.mem_filter.mp hM).2
      have hpm := pmEdges_isPerfectMatchingOn M
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩
      · intro e he; exact hpm.1.1 e (Finset.mem_sdiff.mp he).1
      · intro e₁ he₁ e₂ he₂ hne
        exact hpm.1.2 e₁ (Finset.mem_sdiff.mp he₁).1 e₂ (Finset.mem_sdiff.mp he₂).1 hne
      · ext x
        simp only [matchingVerts, Finset.mem_biUnion, mem_edgeVerts, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨e, ⟨heM, heS⟩, hxe⟩
          rintro ⟨e', he'S, hxe'⟩
          have hne : e ≠ e' := fun h => heS (h ▸ he'S)
          exact Finset.disjoint_left.mp (hpm.1.2 e heM e' (hsub he'S) hne)
            (mem_edgeVerts.mpr hxe) (mem_edgeVerts.mpr hxe')
        · intro hnot
          have hx_mv : x ∈ matchingVerts (pmEdges M) := by rw [hpm.2]; exact Finset.mem_univ x
          obtain ⟨e, heM, hxe⟩ := Finset.mem_biUnion.mp hx_mv
          have heS : e ∉ S := fun h => hnot ⟨e, h, mem_edgeVerts.mp hxe⟩
          exact ⟨e, ⟨heM, heS⟩, mem_edgeVerts.mp hxe⟩
    · intro M₁ hM₁ M₂ hM₂ hEq
      have hsub1 : S ⊆ pmEdges M₁ := (Finset.mem_filter.mp hM₁).2
      have hsub2 : S ⊆ pmEdges M₂ := (Finset.mem_filter.mp hM₂).2
      apply pmEdges_injective
      rw [← Finset.sdiff_union_of_subset hsub1, ← Finset.sdiff_union_of_subset hsub2, hEq]
    · intro S' hS'
      have hpm' := (Finset.mem_filter.mp hS').2
      have hdisj_S : Disjoint S S' := by
        rw [Finset.disjoint_left]; intro e heS heS'
        induction e using Sym2.ind with
        | _ a b =>
          have ha1 : a ∈ matchingVerts S := Finset.mem_biUnion.mpr ⟨s(a, b), heS, mem_edgeVerts.mpr (Sym2.mem_mk_left _ _)⟩
          have ha2 : a ∈ matchingVerts S' := Finset.mem_biUnion.mpr ⟨s(a, b), heS', mem_edgeVerts.mpr (Sym2.mem_mk_left _ _)⟩
          rw [hpm'.2] at ha2
          exact (Finset.mem_sdiff.mp ha2).2 ha1
      have hpm_all : IsPerfectMatchingOn Finset.univ (S ∪ S') := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro e he
          rcases Finset.mem_union.mp he with h | h
          · exact hS.1 e h
          · exact hpm'.1.1 e h
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
          · exact hS.2 e₁ h1 e₂ h2 hne
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxS : x ∈ matchingVerts S := Finset.mem_biUnion.mpr ⟨e₁, h1, hx1⟩
            have hxS' : x ∈ matchingVerts S' := Finset.mem_biUnion.mpr ⟨e₂, h2, hx2⟩
            rw [hpm'.2] at hxS'; exact (Finset.mem_sdiff.mp hxS').2 hxS
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxS' : x ∈ matchingVerts S' := Finset.mem_biUnion.mpr ⟨e₁, h1, hx1⟩
            have hxS : x ∈ matchingVerts S := Finset.mem_biUnion.mpr ⟨e₂, h2, hx2⟩
            rw [hpm'.2] at hxS'; exact (Finset.mem_sdiff.mp hxS').2 hxS
          · exact hpm'.1.2 e₁ h1 e₂ h2 hne
        · ext x
          change x ∈ (S ∪ S').biUnion edgeVerts ↔ x ∈ Finset.univ
          rw [Finset.union_biUnion, Finset.mem_union,
            show S.biUnion edgeVerts = matchingVerts S from rfl,
            show S'.biUnion edgeVerts = matchingVerts S' from rfl, hpm'.2]
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]; exact em _
      obtain ⟨M, hM⟩ := pmEdges_surjective (S ∪ S') hpm_all
      refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hM]; exact Finset.subset_union_left⟩, ?_⟩
      rw [hM, Finset.union_sdiff_cancel_left hdisj_S]
  -- Group by S.card = i ∈ Finset.range (m + 1) and match ratios with invGammaCoeff (2 * m) i!
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter IsMatching,
      S.card ∈ Finset.range (m + 1) := by
    intro S hS; rw [Finset.mem_range]
    have h1 := card_matchingVerts (Finset.mem_filter.mp hS).2
    have h2 : (matchingVerts S).card ≤ 2 * m := by simpa using Finset.card_le_univ (matchingVerts S)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by rw [Finset.mem_range] at hi; omega
  have hfilt : ((Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter IsMatching).filter (fun S => S.card = i) =
      (Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter (fun S => IsMatching S ∧ S.card = i) := by
    ext S; simp
  rw [hfilt]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Sym2 (Fin (2 * m))))).filter (fun S => IsMatching S ∧ S.card = i),
      (((Finset.univ : Finset (PerfectMatching (⊤ : SimpleGraph (Fin (2 * m))))).filter
        (fun M => S ⊆ pmEdges M)).card : ℂ) *
      ((t * ((2 * m : ℕ) : ℂ)) ^ S.card * ∏ e ∈ S, symMatEntry B e) =
      ((∏ j ∈ Finset.range (m - i), (2 * j + 1) : ℕ) : ℂ) * (t * ((2 * m : ℕ) : ℂ)) ^ i *
      ∏ e ∈ S, symMatEntry B e := by
    intro S hS
    have ⟨hSm, hSc⟩ := (Finset.mem_filter.mp hS).2
    rw [hcount S hSm, hSc]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  unfold matchingPolyCoeff
  rw [← mul_assoc]
  congr 1
  -- Verify: ((2m - 1)!!)^{-1} * (2(m - i) - 1)!! * (t * 2m)^i = invGammaCoeff (2m) i * t^i!
  rw [graphPmCount_top_even m, mul_pow, invGammaCoeff, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_prod]
  -- Relate ∏_{j < m} (2j+1) = (∏_{j < m-i} (2j+1)) * (∏_{j < i} (2m - 2j - 1))!
  have hsplit_nat : (∏ j ∈ Finset.range m, (2 * j + 1)) =
      (∏ j ∈ Finset.range (m - i), (2 * j + 1)) * ∏ j ∈ Finset.range i, (2 * m - 2 * j - 1) := by
    have h1 : m = (m - i) + i := by omega
    conv_lhs => rw [h1, Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j => 2 * (m - i + j) + 1) i]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj; omega
  have hsplit_C : ((∏ j ∈ Finset.range m, (2 * j + 1) : ℕ) : ℂ) =
      ((∏ j ∈ Finset.range (m - i), (2 * j + 1) : ℕ) : ℂ) *
      ∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℂ) := by
    rw [hsplit_nat, Nat.cast_mul]; congr 1; simp only [Nat.cast_prod]
  have hne1 : ((∏ j ∈ Finset.range (m - i), (2 * j + 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun j _ => by omega : 0 < ∏ j ∈ Finset.range (m - i), (2 * j + 1)).ne'
  have hne2 : (∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_range] at hj; exact Nat.cast_ne_zero.mpr (by omega)
  simp only [Complex.ofReal_natCast]
  rw [hsplit_C, mul_inv]
  field_simp [hne1, hne2]

/-- **Exact Gamma Inverse-Moment Identity**:
    for `k = 2 * m` (`m ≥ 1`) and `0 ≤ i ≤ m`,
    `(∫_{0}^∞ x^{-i} gammaWeight k x dx) / (∫_{0}^∞ gammaWeight k x dx) = invGammaCoeff k i`. -/
lemma gamma_inv_moment_eq {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i ≤ m) :
    let k := 2 * m
    IntegrableOn (fun x : ℝ => x ^ (-(i : ℝ)) * gammaWeight k x) (Set.Ioi 0) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), x ^ (-(i : ℝ)) * gammaWeight k x) /
      (∫ x in Set.Ioi (0 : ℝ), gammaWeight k x) = invGammaCoeff k i := by
  intro k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
  have hrate_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  -- Compute ∫_{0}^∞ x^{α - 1} exp(-λ x) dx = λ^{-α} * Γ(α) for any α > 0, λ = k / 2 > 0!
  have hgam_eval : ∀ (α : ℝ), 0 < α →
      IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-((k : ℝ) / 2) * x)) (Set.Ioi 0) volume ∧
      (∫ x in Set.Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-((k : ℝ) / 2) * x)) =
        ((k : ℝ) / 2) ^ (-α) * Real.Gamma α := by
    intro α hα
    have hint_std : IntegrableOn (fun u : ℝ => u ^ (α - 1) * Real.exp (-u)) (Set.Ioi 0) volume := by
      simpa [mul_comm] using Real.GammaIntegral_convergent hα
    let g_std : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun u => u ^ (α - 1) * Real.exp (-u))
    have hg_int : Integrable g_std volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint_std
    have hcomp_int : Integrable (fun x : ℝ => g_std (((k : ℝ) / 2) * x)) volume :=
      hg_int.comp_mul_left' hrate_pos.ne'
    have hcomp_eq : ∀ x : ℝ, g_std (((k : ℝ) / 2) * x) =
        (Set.Ioi (0 : ℝ)).indicator (fun x => (((k : ℝ) / 2) * x) ^ (α - 1) * Real.exp (-((k : ℝ) / 2) * x)) x := by
      intro x
      dsimp [g_std]
      by_cases hx : 0 < x
      · have hkx : 0 < ((k : ℝ) / 2) * x := mul_pos hrate_pos hx
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), Set.indicator_of_mem (Set.mem_Ioi.mpr hkx), neg_mul]
      · have hkx : ¬ (0 < ((k : ℝ) / 2) * x) := fun h => hx (pos_of_mul_pos_right h hrate_pos.le)
        simp only [Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx),
          Set.indicator_of_notMem (show ((k : ℝ) / 2) * x ∉ Set.Ioi (0 : ℝ) from hkx)]
    have hscaled_ind : (fun x : ℝ => ((k : ℝ) / 2) ^ (-(α - 1)) * g_std (((k : ℝ) / 2) * x)) =
        (Set.Ioi (0 : ℝ)).indicator (fun x => x ^ (α - 1) * Real.exp (-((k : ℝ) / 2) * x)) := by
      funext x; rw [hcomp_eq x]
      by_cases hx : 0 < x
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
        rw [Real.mul_rpow hrate_pos.le hx.le, ← mul_assoc, ← mul_assoc,
          ← Real.rpow_add hrate_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      · simp only [Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx), mul_zero]
    have hint_target : IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-((k : ℝ) / 2) * x)) (Set.Ioi 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi, ← hscaled_ind]
      exact hcomp_int.const_mul _
    refine ⟨hint_target, ?_⟩
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← hscaled_ind,
      MeasureTheory.integral_const_mul, Measure.integral_comp_mul_left g_std ((k : ℝ) / 2),
      abs_of_pos (inv_pos.mpr hrate_pos), smul_eq_mul]
    have hgam : ∫ u : ℝ, g_std u = Real.Gamma α := by
      dsimp [g_std]; rw [MeasureTheory.integral_indicator measurableSet_Ioi, Real.Gamma_eq_integral hα]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
    rw [hgam, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_add hrate_pos]
    congr 1; ring
  have hα0_pos : 0 < ((k : ℝ) + 1) / 2 := by positivity
  have hαi_pos : 0 < ((k : ℝ) + 1) / 2 - (i : ℝ) := by
    have hle : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
    have hk_eq : (k : ℝ) = 2 * (m : ℝ) := by dsimp [k]; push_cast; ring
    linarith
  have h0 := hgam_eval (((k : ℝ) + 1) / 2) hα0_pos
  have hi_ev := hgam_eval (((k : ℝ) + 1) / 2 - (i : ℝ)) hαi_pos
  have heq0 : Set.EqOn (fun x : ℝ => gammaWeight k x)
      (fun x : ℝ => x ^ ((((k : ℝ) + 1) / 2) - 1) * Real.exp (-((k : ℝ) / 2) * x)) (Set.Ioi 0) := by
    intro x _
    dsimp [gammaWeight]; congr 2 <;> ring
  have heqi : Set.EqOn (fun x : ℝ => x ^ (-(i : ℝ)) * gammaWeight k x)
      (fun x : ℝ => x ^ ((((k : ℝ) + 1) / 2 - (i : ℝ)) - 1) * Real.exp (-((k : ℝ) / 2) * x)) (Set.Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    dsimp [gammaWeight]
    rw [← mul_assoc, ← Real.rpow_add hx_pos]
    congr 2 <;> ring
  refine ⟨hi_ev.1.congr_fun heqi.symm measurableSet_Ioi, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heqi,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq0, hi_ev.2, h0.2]
  -- Evaluate Γ((k+1)/2) / Γ((k+1)/2 - i) = ∏_{j < i} ((k - 2j - 1) / 2)!
  have hgam_ratio : Real.Gamma (((k : ℝ) + 1) / 2) =
      (∏ j ∈ Finset.range i, (((k - 2 * j - 1 : ℕ) : ℝ) / 2)) * Real.Gamma (((k : ℝ) + 1) / 2 - (i : ℝ)) := by
    have hgen : ∀ r : ℕ, r ≤ m →
        Real.Gamma (((k : ℝ) + 1) / 2) =
          (∏ j ∈ Finset.range r, (((k - 2 * j - 1 : ℕ) : ℝ) / 2)) * Real.Gamma (((k : ℝ) + 1) / 2 - (r : ℝ)) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ihr =>
        intro hr
        rw [ihr (by omega), Finset.prod_range_succ, mul_assoc]
        congr 1
        have hpos_r : 0 < ((k : ℝ) + 1) / 2 - ((r + 1 : ℕ) : ℝ) := by
          have hk_eq : (k : ℝ) = 2 * (m : ℝ) := by dsimp [k]; push_cast; ring
          have hrm : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
          linarith
        have hshift : ((k : ℝ) + 1) / 2 - (r : ℝ) = (((k : ℝ) + 1) / 2 - ((r + 1 : ℕ) : ℝ)) + 1 := by
          push_cast; ring
        rw [hshift, Real.Gamma_add_one hpos_r.ne']
        congr 1
        have hnat_sub : ((k - 2 * r - 1 : ℕ) : ℝ) = (k : ℝ) - 2 * (r : ℝ) - 1 := by
          have hle : 2 * r + 1 ≤ k := by dsimp [k]; omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]; push_cast; ring
        rw [hnat_sub]; push_cast; ring
    exact hgen i hi
  rw [hgam_ratio]
  have hgam_ne : Real.Gamma (((k : ℝ) + 1) / 2 - (i : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hαi_pos).ne'
  have hprod_div : ∏ j ∈ Finset.range i, (((k - 2 * j - 1 : ℕ) : ℝ) / 2) =
      (∏ j ∈ Finset.range i, ((k - 2 * j - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ i := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hprod_ne : ∏ j ∈ Finset.range i, ((k - 2 * j - 1 : ℕ) : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => by
      rw [Finset.mem_range] at hj; exact Nat.cast_ne_zero.mpr (by dsimp [k]; omega)
  have hpow_ratio : ((k : ℝ) / 2) ^ (-(((k : ℝ) + 1) / 2 - (i : ℝ))) / ((k : ℝ) / 2) ^ (-(((k : ℝ) + 1) / 2)) =
      ((k : ℝ) / 2) ^ i := by
    rw [← Real.rpow_sub hrate_pos, ← Real.rpow_natCast]; congr 1; ring
  unfold invGammaCoeff
  rw [hprod_div]
  calc (((k : ℝ) / 2) ^ (-(((k : ℝ) + 1) / 2 - (i : ℝ))) * Real.Gamma (((k : ℝ) + 1) / 2 - (i : ℝ))) /
        (((k : ℝ) / 2) ^ (-(((k : ℝ) + 1) / 2)) *
          ((∏ j ∈ Finset.range i, ((k - 2 * j - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ i *
            Real.Gamma (((k : ℝ) + 1) / 2 - (i : ℝ))))
      = (((k : ℝ) / 2) ^ (-(((k : ℝ) + 1) / 2 - (i : ℝ))) / ((k : ℝ) / 2) ^ (-(((k : ℝ) + 1) / 2))) *
          ((2 : ℝ) ^ i / ∏ j ∈ Finset.range i, ((k - 2 * j - 1 : ℕ) : ℝ)) := by
        have h2ne : (2 : ℝ) ^ i ≠ 0 := by positivity
        field_simp [hgam_ne, hprod_ne, h2ne, (Real.rpow_pos_of_pos hrate_pos _).ne']
        exact div_self (by convert hgam_ne using 2; ring)
    _ = ((k : ℝ) / 2) ^ i * ((2 : ℝ) ^ i / ∏ j ∈ Finset.range i, ((k - 2 * j - 1 : ℕ) : ℝ)) := by
        rw [hpow_ratio]
    _ = (k : ℝ) ^ i / ∏ j ∈ Finset.range i, ((k - 2 * j - 1 : ℕ) : ℝ) := by
        rw [div_pow]; field_simp [hprod_ne]

/-- **Exact Inverse-Gamma Representation (`paper.tex` Theorem 3.2(iii), line 565)**:
    for even `k = 2 * m` (`m ≥ 1`), any `B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ`, and all `t : ℂ`:
    `W_B(t) = (∫_{0}^∞ gammaWeight (2m) x dx)⁻¹ * ∫_{0}^∞ gammaWeight (2m) x * R_B(t / x) dx`. -/
theorem normPmPoly_eq_gamma_exp {m : ℕ} (hm : 1 ≤ m)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (t : ℂ) :
    normPmPoly B t =
      (((∫ x in Set.Ioi (0 : ℝ), gammaWeight (2 * m) x) : ℝ) : ℂ)⁻¹ *
        ∫ x in Set.Ioi (0 : ℝ), (gammaWeight (2 * m) x : ℂ) * matchingPoly B (t / (x : ℂ)) := by
  have hint_i : ∀ i ∈ Finset.range (m + 1),
      IntegrableOn (fun x : ℝ => (gammaWeight (2 * m) x : ℂ) * ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i))
        (Set.Ioi 0) volume := by
    intro i hi
    have him : i ≤ m := by rw [Finset.mem_range] at hi; omega
    have hreal := (gamma_inv_moment_eq hm him).1
    have hC : IntegrableOn (fun x : ℝ => ((x ^ (-(i : ℝ)) * gammaWeight (2 * m) x : ℝ) : ℂ) *
        (t ^ i * matchingPolyCoeff B i)) (Set.Ioi 0) volume :=
      (Complex.ofRealCLM.integrable_comp hreal).mul_const _
    refine hC.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    dsimp only
    rw [div_pow, Complex.ofReal_mul, Real.rpow_neg hx_pos.le, Real.rpow_natCast,
      Complex.ofReal_inv, Complex.ofReal_pow]
    ring
  have hrew : ∀ x ∈ Set.Ioi (0 : ℝ),
      (gammaWeight (2 * m) x : ℂ) * matchingPoly B (t / (x : ℂ)) =
      ∑ i ∈ Finset.range (m + 1), (gammaWeight (2 * m) x : ℂ) * ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i) := by
    intro x _
    rw [matchingPoly_eq_sum_coeff, show 2 * m / 2 = m by omega, Finset.mul_sum]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hrew,
    MeasureTheory.integral_finsetSum _ fun i hi => hint_i i hi, Finset.mul_sum,
    normPmPoly_eq_sum_invGammaCoeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by rw [Finset.mem_range] at hi; omega
  have hmom := (gamma_inv_moment_eq hm him).2
  have hterm : ∫ x in Set.Ioi (0 : ℝ), (gammaWeight (2 * m) x : ℂ) * ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i) =
      (((∫ x in Set.Ioi (0 : ℝ), x ^ (-(i : ℝ)) * gammaWeight (2 * m) x) : ℝ) : ℂ) *
        (t ^ i * matchingPolyCoeff B i) := by
    have heq : Set.EqOn (fun x : ℝ => (gammaWeight (2 * m) x : ℂ) * ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i))
        (fun x : ℝ => ((x ^ (-(i : ℝ)) * gammaWeight (2 * m) x : ℝ) : ℂ) * (t ^ i * matchingPolyCoeff B i)) (Set.Ioi 0) := by
      intro x hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      dsimp only
      rw [div_pow, Complex.ofReal_mul, Real.rpow_neg hx_pos.le, Real.rpow_natCast,
        Complex.ofReal_inv, Complex.ofReal_pow]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_mul_const]
    congr 1
    exact Complex.ofRealCLM.integral_comp_comm (gamma_inv_moment_eq hm him).1
  rw [hterm, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← hmom, Complex.ofReal_div, div_eq_mul_inv, mul_comm]
  ring

/-! ### Part 2: Centered Gamma Potential, Denominator Bounds, and Outer Tail Estimate -/

/-- Centered Gamma weight equals `e^{k/2} * gammaWeight k x` on `(0, ∞)`. -/
lemma centered_gammaWeight_eq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) = Real.exp ((k : ℝ) / 2) * gammaWeight k x := by
  dsimp [psiGamma, gammaWeight]
  have h1 : Real.exp ((k : ℝ) * ((1 / 2 : ℝ) * (Real.log x - x + 1))) =
      x ^ ((k : ℝ) / 2) * Real.exp (-(k : ℝ) * x / 2) * Real.exp ((k : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [h1]
  have h2 : x ^ ((k : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) = x ^ (((k : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  calc x ^ ((k : ℝ) / 2) * Real.exp (-(k : ℝ) * x / 2) * Real.exp ((k : ℝ) / 2) * x ^ (-(1 / 2 : ℝ))
      = Real.exp ((k : ℝ) / 2) * ((x ^ ((k : ℝ) / 2) * x ^ (-(1 / 2 : ℝ))) * Real.exp (-(k : ℝ) * x / 2)) := by ring
    _ = Real.exp ((k : ℝ) / 2) * (x ^ (((k : ℝ) - 1) / 2) * Real.exp (-(k : ℝ) * x / 2)) := by rw [h2]

/-- Elementary universal upper bound `invGammaCoeff (2m) i ≤ exp(2m)` for all `0 ≤ i ≤ m`. -/
lemma invGammaCoeff_le_exp_k (m i : ℕ) (hi : i ≤ m) :
    invGammaCoeff (2 * m) i ≤ Real.exp ((2 * m : ℕ) : ℝ) := by
  -- First show invGammaCoeff (2m) i ≤ invGammaCoeff (2m) m (monotone in i since 2m / (2m - 2j - 1) ≥ 1)!
  have hmono : invGammaCoeff (2 * m) i ≤ invGammaCoeff (2 * m) m := by
    unfold invGammaCoeff
    have hsplit : ∏ j ∈ Finset.range m, ((2 * m - 2 * j - 1 : ℕ) : ℝ) =
        (∏ j ∈ Finset.range i, ((2 * m - 2 * j - 1 : ℕ) : ℝ)) *
        ∏ j ∈ Finset.range (m - i), ((2 * m - 2 * (i + j) - 1 : ℕ) : ℝ) := by
      have hm : m = i + (m - i) := by omega
      conv_lhs => rw [hm, Finset.prod_range_add]
      simp only [← hm]
    have hpow : ((2 * m : ℕ) : ℝ) ^ m = ((2 * m : ℕ) : ℝ) ^ i * ((2 * m : ℕ) : ℝ) ^ (m - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, hpow, mul_div_mul_comm]
    refine le_mul_of_one_le_right (div_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) ?_
    have hden_pos : 0 < ∏ j ∈ Finset.range (m - i), ((2 * m - 2 * (i + j) - 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun j hj => by rw [Finset.mem_range] at hj; exact Nat.cast_pos.mpr (by omega)
    rw [one_le_div hden_pos]
    calc ∏ j ∈ Finset.range (m - i), ((2 * m - 2 * (i + j) - 1 : ℕ) : ℝ)
      _ ≤ ∏ _j ∈ Finset.range (m - i), ((2 * m : ℕ) : ℝ) := by
          gcongr; exact_mod_cast (by omega : 2 * m - 2 * (i + _) - 1 ≤ 2 * m)
      _ = ((2 * m : ℕ) : ℝ) ^ (m - i) := by simp
  refine hmono.trans ?_
  -- Bound invGammaCoeff (2m) m = (2m)^m * (2^m * m!) / (2m)! ≤ (2m)^{2m} / (2m)! ≤ exp(2m)!
  unfold invGammaCoeff
  have hfact_id : (∏ j ∈ Finset.range m, (2 * m - 2 * j - 1)) * (2 ^ m * m.factorial) = (2 * m).factorial := by
    have hrev : ∏ j ∈ Finset.range m, (2 * m - 2 * j - 1) = ∏ j ∈ Finset.range m, (2 * j + 1) := by
      rw [← Finset.prod_range_reflect (fun j => 2 * j + 1) m]
      refine Finset.prod_congr rfl fun j hj => by rw [Finset.mem_range] at hj; omega
    rw [hrev]
    have hfact_prod : ∀ n : ℕ, (∏ j ∈ Finset.range n, (2 * j + 1)) * (2 ^ n * n.factorial) = (2 * n).factorial := by
      intro n
      induction n with
      | zero => simp
      | succ r ihr =>
        rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ,
          show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        calc (∏ j ∈ Finset.range r, (2 * j + 1)) * (2 * r + 1) * (2 ^ r * 2 * ((r + 1) * r.factorial))
            = ((∏ j ∈ Finset.range r, (2 * j + 1)) * (2 ^ r * r.factorial)) * ((2 * r + 1) * (2 * r + 2)) := by ring
          _ = (2 * r).factorial * ((2 * r + 1) * (2 * r + 2)) := by rw [ihr]
          _ = (2 * r + 1 + 1) * ((2 * r + 1) * (2 * r).factorial) := by ring
    exact hfact_prod m
  have hfact_R : (∏ j ∈ Finset.range m, ((2 * m - 2 * j - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ m * (m.factorial : ℝ)) =
      ((2 * m).factorial : ℝ) := by
    have h1 : ((∏ j ∈ Finset.range m, (2 * m - 2 * j - 1)) * (2 ^ m * m.factorial) : ℕ) = (2 * m).factorial := hfact_id
    exact_mod_cast h1
  have hprod_ne : (∏ j ∈ Finset.range m, ((2 * m - 2 * j - 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => by rw [Finset.mem_range] at hj; exact Nat.cast_ne_zero.mpr (by omega)
  have hrew : ((2 * m : ℕ) : ℝ) ^ m / ∏ j ∈ Finset.range m, ((2 * m - 2 * j - 1 : ℕ) : ℝ) =
      (((2 * m : ℕ) : ℝ) ^ m * ((2 : ℝ) ^ m * (m.factorial : ℝ))) / ((2 * m).factorial : ℝ) := by
    rw [← hfact_R]; field_simp [hprod_ne]
  rw [hrew]
  have h2m_fact : (2 : ℝ) ^ m * (m.factorial : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ m := by
    have hmf : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    calc (2 : ℝ) ^ m * (m.factorial : ℝ) ≤ (2 : ℝ) ^ m * (m : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hmf (by positivity)
      _ = ((2 * m : ℕ) : ℝ) ^ m := by rw [← mul_pow]; push_cast; rfl
  calc (((2 * m : ℕ) : ℝ) ^ m * ((2 : ℝ) ^ m * (m.factorial : ℝ))) / ((2 * m).factorial : ℝ)
      ≤ (((2 * m : ℕ) : ℝ) ^ m * ((2 * m : ℕ) : ℝ) ^ m) / ((2 * m).factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2m_fact (by positivity)) (by positivity)
    _ = ((2 * m : ℕ) : ℝ) ^ (2 * m) / ((2 * m).factorial : ℝ) := by rw [← pow_add, two_mul]
    _ ≤ Real.exp ((2 * m : ℕ) : ℝ) := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) (2 * m)

/-- Elementary bounds on the centered Gamma normalizer `J_k := ∫_{0}^∞ exp(k ψ(x)) x^{-1/2} dx`:
    for all `k ≥ 16`, `(1/4) / √k ≤ J_k ≤ 4`. -/
lemma centered_gamma_normalizer_bounds {k : ℕ} (hk : 16 ≤ k) :
    let J_k : ℝ := ∫ x in Set.Ioi (0 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))
    IntegrableOn (fun x : ℝ => Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) volume ∧
    (1 / 4 : ℝ) / Real.sqrt (k : ℝ) ≤ J_k ∧ J_k ≤ 4 := by
  intro J_k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpsi_le0 : ∀ x : ℝ, 0 < x → psiGamma x ≤ 0 := fun x hx => by
    dsimp [psiGamma]; linarith [Real.log_le_sub_one_of_pos hx]
  -- Integrability via comparison with gammaWeight (using 16 ≤ k ⇒ (k+1)/2 > 0):
  have hint_Jk : IntegrableOn (fun x : ℝ => Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) volume := by
    have hstd := Real.GammaIntegral_convergent (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
    -- Scale u = (k/2) x on Set.Ioi 0
    let g_std : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun u => u ^ ((((k : ℝ) + 1) / 2) - 1) * Real.exp (-u))
    have hg : Integrable g_std volume := (integrable_indicator_iff measurableSet_Ioi).mpr (by simpa [mul_comm] using hstd)
    have hcomp := (hg.comp_mul_left' (show ((k : ℝ) / 2) ≠ 0 by positivity)).const_mul
      (Real.exp ((k : ℝ) / 2) * ((k : ℝ) / 2) ^ (-((((k : ℝ) + 1) / 2) - 1)))
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp [g_std]
    by_cases hx : 0 < x
    · have hkx : 0 < ((k : ℝ) / 2) * x := mul_pos (by positivity) hx
      simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), Set.indicator_of_mem (Set.mem_Ioi.mpr hkx)]
      rw [centered_gammaWeight_eq k hx, gammaWeight, Real.mul_rpow (by positivity) hx.le]
      have hpow_c : ((k : ℝ) / 2) ^ (-((((k : ℝ) + 1) / 2) - 1)) * ((k : ℝ) / 2) ^ ((((k : ℝ) + 1) / 2) - 1) = 1 := by
        rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      have hexp1 : (((k : ℝ) + 1) / 2) - 1 = ((k : ℝ) - 1) / 2 := by ring
      have hexp2 : -(((k : ℝ) / 2) * x) = -(k : ℝ) * x / 2 := by ring
      rw [hexp1, hexp2]
      calc Real.exp ((k : ℝ) / 2) * ((k : ℝ) / 2) ^ (-(((k : ℝ) - 1) / 2)) *
              (((k : ℝ) / 2) ^ (((k : ℝ) - 1) / 2) * x ^ (((k : ℝ) - 1) / 2) * Real.exp (-(k : ℝ) * x / 2))
          = Real.exp ((k : ℝ) / 2) * ((((k : ℝ) / 2) ^ (-(((k : ℝ) - 1) / 2)) * ((k : ℝ) / 2) ^ (((k : ℝ) - 1) / 2)) *
              (x ^ (((k : ℝ) - 1) / 2) * Real.exp (-(k : ℝ) * x / 2))) := by ring
        _ = Real.exp ((k : ℝ) / 2) * (x ^ (((k : ℝ) - 1) / 2) * Real.exp (-(k : ℝ) * x / 2)) := by
            rw [← hexp1, hpow_c, one_mul]
    · have hkx : ¬ (0 < ((k : ℝ) / 2) * x) := fun h => hx (pos_of_mul_pos_right h (by positivity))
      simp only [Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx),
        Set.indicator_of_notMem (show ((k : ℝ) / 2) * x ∉ Set.Ioi (0 : ℝ) from hkx), mul_zero]
  refine ⟨hint_Jk, ?_, ?_⟩
  · -- Lower bound: restrict to [1, 1 + 1 / √k] where ψ(x) ≥ -(x - 1)²/2 ≥ -1/(2k) and x^{-1/2} ≥ 1/2!
    let a := (1 : ℝ) + (Real.sqrt (k : ℝ))⁻¹
    have ha_le : a ≤ 2 := by
      have hsk : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [show (4 : ℝ) = Real.sqrt 16 from by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
      dsimp [a]; have : (Real.sqrt (k : ℝ))⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hsub : Set.Icc (1 : ℝ) a ⊆ Set.Ioi (0 : ℝ) := fun x hx => by
      simp only [Set.mem_Ioi]; linarith [hx.1]
    have hlo_pt : ∀ x ∈ Set.Icc (1 : ℝ) a,
        (1 / 4 : ℝ) ≤ Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) := by
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      -- log x ≥ (x - 1) - (x - 1)² for x ≥ 1 (from log(1/x) ≤ 1/x - 1 ⇒ log x ≥ 1 - 1/x = (x-1)/x ≥ (x-1) - (x-1)²)!
      have hlog_lo : Real.log x ≥ (x - 1) - (x - 1) ^ 2 := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
        rw [Real.log_inv] at hinv
        have h1 : 1 - x⁻¹ ≤ Real.log x := by linarith
        have h2 : (x - 1) - (x - 1) ^ 2 ≤ 1 - x⁻¹ := by
          have hmul : x⁻¹ * x = 1 := inv_mul_cancel₀ hx_pos.ne'
          rw [← mul_le_mul_iff_left₀ hx_pos]
          nlinarith [hx.1, sq_nonneg (x - 1)]
        linarith
      have hpsi_lo : psiGamma x ≥ -(1 / (2 * (k : ℝ))) := by
        dsimp [psiGamma]
        have hx1 : x - 1 ≤ (Real.sqrt (k : ℝ))⁻¹ := by dsimp [a] at hx; linarith [hx.2]
        have hsq : (x - 1) ^ 2 ≤ (k : ℝ)⁻¹ := by
          calc (x - 1) ^ 2 ≤ ((Real.sqrt (k : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) hx1 2
            _ = (k : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hk_pos.le]
        have : (1 / (2 * (k : ℝ))) = (1 / 2 : ℝ) * (k : ℝ)⁻¹ := by ring
        linarith
      have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp ((k : ℝ) * psiGamma x) := by
        have h1 : -(1 / 2 : ℝ) ≤ (k : ℝ) * psiGamma x := by
          have := mul_le_mul_of_nonneg_left hpsi_lo hk_pos.le
          have hsimp : (k : ℝ) * -(1 / (2 * (k : ℝ))) = -(1 / 2 : ℝ) := by field_simp [hk_pos.ne']
          linarith
        have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have h := Real.add_one_le_exp (1 / 2 : ℝ)
          rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          have he1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
          have he2 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact h2.trans (Real.exp_le_exp.mpr h1)
      have hx_pow : (1 / 2 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hx_pos.le, ← Real.sqrt_eq_rpow, le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr hx_pos)]
        have : x ≤ 4 := by linarith [hx.2]
        calc Real.sqrt x ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ = (1 / 2 : ℝ)⁻¹ := by norm_num
      nlinarith
    have hconst_int : IntegrableOn (fun _ : ℝ => (1 / 4 : ℝ)) (Set.Icc 1 a) volume := integrableOn_const
    have hmon := MeasureTheory.setIntegral_mono_on hconst_int (hint_Jk.mono_set hsub) measurableSet_Icc hlo_pt
    have hnonneg_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _)
    have hsub_le := MeasureTheory.setIntegral_mono_set hint_Jk hnonneg_ae (MeasureTheory.ae_of_all _ fun _ h => hsub h)
    have hconst_eval : ∫ _x in Set.Icc (1 : ℝ) a, (1 / 4 : ℝ) = (1 / 4 : ℝ) / Real.sqrt (k : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by dsimp [a]; linarith [inv_nonneg.mpr (Real.sqrt_nonneg (k : ℝ))])]
      dsimp [a]; ring
    linarith
  · -- Upper bound: split (0, ∞) = (0, 2] ∪ (2, ∞)!
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 2 ∪ Set.Ioi (2 : ℝ) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; by_cases h2 : x ≤ 2; exact Or.inl ⟨hx, h2⟩; exact Or.inr (not_le.mp h2)
      · rintro (⟨hx, _⟩ | hx) <;> linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 2) (Set.Ioi (2 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
    have hsub1 : Set.Ioc (0 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun _ h => h.1
    have hsub2 : Set.Ioi (2 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun _ h => by simp only [Set.mem_Ioi] at h ⊢; linarith
    have hsplit : J_k = (∫ x in Set.Ioc (0 : ℝ) 2, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))) +
        ∫ x in Set.Ioi (2 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) := by
      dsimp [J_k]; rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_Jk.mono_set hsub1) (hint_Jk.mono_set hsub2)]
    -- On (0, 2]: exp(k ψ(x)) ≤ 1, so ∫_0^2 x^{-1/2} dx = 2 √2 ≤ 3!
    have hpart1 : ∫ x in Set.Ioc (0 : ℝ) 2, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) ≤ 3 := by
      have hint_sq : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 2) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2) (by norm_num : (-1 : ℝ) < -(1 / 2))).1
      have hmono := MeasureTheory.setIntegral_mono_on (hint_Jk.mono_set hsub1) hint_sq measurableSet_Ioc fun x hx => by
        have h1 : Real.exp ((k : ℝ) * psiGamma x) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hk_pos.le (hpsi_le0 x hx.1))
        exact mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) h1
      have heval : ∫ x in Set.Ioc (0 : ℝ) 2, x ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt 2 := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
        have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
        rw [h0, sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        ring
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    -- On (2, ∞): ψ(x) ≤ -(x - 2)/4 and x^{-1/2} ≤ 1, so ∫_2^∞ ≤ ∫_2^∞ exp(-(x - 2)) dx = 1!
    have hpart2 : ∫ x in Set.Ioi (2 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have hint_exp : IntegrableOn (fun x : ℝ => Real.exp (-(x - 2))) (Set.Ioi 2) volume := by
        have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 2) volume :=
          (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 2).congr_fun (fun x _ => by simp) measurableSet_Ioi
        refine MeasureTheory.IntegrableOn.congr_fun (h1.const_mul (Real.exp 2)) (fun x _ => ?_) measurableSet_Ioi
        rw [← Real.exp_add]; congr 1; ring
      have hmono := MeasureTheory.setIntegral_mono_on (hint_Jk.mono_set hsub2) hint_exp measurableSet_Ioi fun x hx => by
        have hx2 : 2 < x := Set.mem_Ioi.mp hx
        have hlog : Real.log x ≤ Real.log 2 + (x - 2) / 2 := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 2 by linarith)
          rw [Real.log_div (by linarith) (by norm_num)] at h1; linarith
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have hpsi2 : psiGamma x ≤ -(x - 2) / 4 := by dsimp [psiGamma]; linarith
        have hkx : (k : ℝ) * psiGamma x ≤ -(x - 2) := by
          have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        have hx_le1 : x ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by linarith), inv_le_one_iff₀]; right
          exact Real.one_le_rpow (by linarith) (by norm_num)
        calc Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))
            ≤ Real.exp ((k : ℝ) * psiGamma x) * 1 := mul_le_mul_of_nonneg_left hx_le1 (Real.exp_pos _).le
          _ ≤ Real.exp (-(x - 2)) := by rw [mul_one]; exact Real.exp_le_exp.mpr hkx
      have heval : ∫ x in Set.Ioi (2 : ℝ), Real.exp (-(x - 2)) = 1 := by
        have hrew : Set.EqOn (fun x : ℝ => Real.exp (-(x - 2))) (fun x : ℝ => Real.exp 2 * Real.exp ((-1 : ℝ) * x)) (Set.Ioi 2) := by
          intro x _; dsimp only; rw [← Real.exp_add]; congr 1; ring
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hrew, MeasureTheory.integral_const_mul,
          integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 2, neg_div_neg_eq, div_one, ← Real.exp_add]
        norm_num
      linarith
    linarith

set_option maxHeartbeats 600000 in
/-- **Outer Gamma Tail Bound (`paper.tex` Step 4, line 643)**:
    If `k = 2 * m ≥ 200`, `0 < R_rad`, `‖t‖ ≤ R_rad * Real.exp (-64)`, `0 < ε ≤ 1 / 1000`,
    and `‖matchingPoly B z‖ ≤ Real.exp (ε * k)` for all `‖z‖ ≤ R_rad`, then the outer integral over
    `(0, 3/4) ∪ (5/4, ∞)` divided by `J_k` has norm at most `Real.exp (-(k : ℝ) / 500)`. -/
lemma gamma_outer_tail_le {m : ℕ} (hm : 1000000 ≤ m)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (t : ℂ)
    {R_rad ε : ℝ} (hR : 0 < R_rad) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 1000)
    (ht_le : ‖t‖ ≤ R_rad * Real.exp (-64))
    (hRB_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) R_rad, ‖matchingPoly B z‖ ≤ Real.exp (ε * ((2 * m : ℕ) : ℝ))) :
    let k := 2 * m
    let J_k : ℝ := ∫ x in Set.Ioi (0 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))
    let outer : Set ℝ := Set.Ioo (0 : ℝ) (3 / 4) ∪ Set.Ioi (5 / 4)
    ‖(J_k : ℂ)⁻¹ * ∫ x in outer,
      ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * matchingPoly B (t / (x : ℂ))‖ ≤
      Real.exp (-((k : ℝ) / 500)) := by
  intro k J_k outer
  have hk_ge : 2000000 ≤ k := by dsimp [k]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have ⟨hJk_int, hJk_lo, hJk_hi⟩ := centered_gamma_normalizer_bounds (k := k) (by omega)
  have hJk_pos : 0 < J_k := lt_of_lt_of_le (by positivity) hJk_lo
  -- Step 1: Cauchy bound on coefficients ‖matchingPolyCoeff B i‖ ≤ exp(ε k) * R_rad^{-i}!
  have hcoeff_bd : ∀ i : ℕ, i ≤ m →
      ‖matchingPolyCoeff B i‖ ≤ Real.exp (ε * (k : ℝ)) / R_rad ^ i := by
    intro i hi
    have hdiff : Differentiable ℂ (matchingPoly B) := by unfold matchingPoly; fun_prop
    let rad : NNReal := ⟨R_rad, hR.le⟩
    have hrad_pos : (0 : NNReal) < rad := by exact_mod_cast hR
    have hfps := hdiff.differentiableOn.hasFPowerSeriesOnBall (c := 0) (R := rad) hrad_pos
    -- Match cauchyPowerSeries (matchingPoly B) 0 rad i (fun _ => 1) = matchingPolyCoeff B i via power_series_coeff_eq!
    have hcb_all : ∀ j : ℕ, ‖cauchyPowerSeries (matchingPoly B) 0 rad j (fun _ => 1)‖ ≤
        Real.exp (ε * (k : ℝ)) * (R_rad⁻¹) ^ j := by
      intro j
      have hcb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        (n := j) (c := (0 : ℂ)) (R := R_rad) (C := Real.exp (ε * (k : ℝ))) hR hdiff.diffContOnCl
        (fun z hz => hRB_bd z (by
          rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖z‖ = R_rad := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          exact this.le))
      have hfac := hfps.factorial_smul (y := (1 : ℂ)) j
      have hiter : iteratedDeriv j (matchingPoly B) 0 =
          (j.factorial : ℂ) * cauchyPowerSeries (matchingPoly B) 0 rad j (fun _ => 1) := by
        rw [iteratedDeriv_eq_iteratedFDeriv, ← hfac]; simp [nsmul_eq_mul]
      rw [hiter, norm_mul, Complex.norm_natCast] at hcb
      have hfj : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hRpow : (0 : ℝ) < R_rad ^ j := pow_pos hR j
      have h1 : ‖cauchyPowerSeries (matchingPoly B) 0 rad j (fun _ => 1)‖ ≤ Real.exp (ε * (k : ℝ)) / R_rad ^ j := by
        rw [le_div_iff₀ hRpow]; rw [le_div_iff₀ hRpow] at hcb; nlinarith
      exact h1.trans (le_of_eq (by rw [div_eq_mul_inv, inv_pow]))
    let aL : ℕ → ℂ := fun j => cauchyPowerSeries (matchingPoly B) 0 rad j (fun _ => 1)
    let aR : ℕ → ℂ := fun j => if j ≤ m then matchingPolyCoeff B j else 0
    let C_coeff : ℝ := max (Real.exp (ε * (k : ℝ))) (∑ j ∈ Finset.range (m + 1), ‖matchingPolyCoeff B j‖) + 1
    let R_inv : ℝ := max R_rad⁻¹ 1
    have hcoeff_eq : aL i = aR i := by
      have hRinv_pos : 0 < R_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hδR_lt : min (R_rad / 2) (1 / (2 * R_inv)) * R_inv < 1 := by
        calc min (R_rad / 2) (1 / (2 * R_inv)) * R_inv
            ≤ (1 / (2 * R_inv)) * R_inv := mul_le_mul_of_nonneg_right (min_le_right _ _) hRinv_pos.le
          _ = 1 / 2 := by field_simp [hRinv_pos.ne']
          _ < 1 := by norm_num
      refine power_series_coeff_eq (a := aL) (b := aR) (C := C_coeff) (R := R_inv) (δ := min (R_rad / 2) (1 / (2 * R_inv)))
        (lt_min (by positivity) (by positivity))
        (by dsimp [C_coeff]; positivity)
        hRinv_pos.le
        hδR_lt
        (fun j => (hcb_all j).trans (mul_le_mul (by dsimp [C_coeff]; linarith [le_max_left (Real.exp (ε * (k : ℝ))) (∑ j ∈ Finset.range (m + 1), ‖matchingPolyCoeff B j‖)])
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) j) (by positivity) (by dsimp [C_coeff]; positivity)))
        (fun j => by
          dsimp [aR]; split_ifs with hjm
          · have h1 : ‖matchingPolyCoeff B j‖ ≤ ∑ l ∈ Finset.range (m + 1), ‖matchingPolyCoeff B l‖ :=
              Finset.single_le_sum (f := fun l => ‖matchingPolyCoeff B l‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_range.mpr (by omega))
            have h2 : (1 : ℝ) ≤ R_inv ^ j := one_le_pow₀ (le_max_right _ _)
            have h3 : ∑ l ∈ Finset.range (m + 1), ‖matchingPolyCoeff B l‖ ≤ C_coeff := by
              dsimp [C_coeff]; linarith [le_max_right (Real.exp (ε * (k : ℝ))) (∑ l ∈ Finset.range (m + 1), ‖matchingPolyCoeff B l‖)]
            nlinarith [norm_nonneg (matchingPolyCoeff B j)]
          · rw [norm_zero]; positivity)
        (fun r hr0 hrδ => ?_) i
      have hr_lt : r < R_rad := lt_of_lt_of_le hrδ ((min_le_left _ _).trans (by linarith))
      have hball : (r : ℂ) ∈ Metric.eball (0 : ℂ) rad := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hr_lt
      have hL := hfps.hasSum hball
      have hL_rew : (fun j : ℕ => (r : ℂ) ^ j * aL j) = fun j => cauchyPowerSeries (matchingPoly B) 0 rad j (fun _ => (r : ℂ)) :=
        funext fun j => by
          simp [aL]
      rw [hL_rew, hL.tsum_eq, zero_add]
      have hR_sum : ∑' j : ℕ, (r : ℂ) ^ j * aR j = ∑ j ∈ Finset.range (m + 1), (r : ℂ) ^ j * matchingPolyCoeff B j := by
        rw [tsum_eq_sum (s := Finset.range (m + 1))]
        · refine Finset.sum_congr rfl fun j hj => by simp [aR, show j ≤ m by rw [Finset.mem_range] at hj; omega]
        · intro j hj; have hgt : ¬ (j ≤ m) := by rw [Finset.mem_range] at hj; omega
          simp [aR, hgt]
      rw [hR_sum, matchingPoly_eq_sum_coeff, show k / 2 = m by dsimp [k]; omega]
    have hEq_i : matchingPolyCoeff B i = aL i := by simpa [aR, hi] using hcoeff_eq.symm
    rw [hEq_i, div_eq_mul_inv, ← inv_pow]
    exact hcb_all i
  -- Step 2: Expand matchingPoly B (t / x) = ∑_{i ≤ m} (t / x)^i * matchingPolyCoeff B i and bound term by term!
  have houter_meas : MeasurableSet outer := measurableSet_Ioo.union measurableSet_Ioi
  have houter_sub : outer ⊆ Set.Ioi (0 : ℝ) := fun x hx => by
    rcases hx with h | h
    · exact h.1
    · simp only [Set.mem_Ioi] at h ⊢; linarith
  have hint_term : ∀ i ∈ Finset.range (m + 1),
      IntegrableOn (fun x : ℝ => ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)) outer volume := by
    intro i hi
    have him : i ≤ m := by rw [Finset.mem_range] at hi; omega
    have hreal := (gamma_inv_moment_eq (m := m) (by omega) him).1
    have hC : IntegrableOn (fun x : ℝ => (((Real.exp ((k : ℝ) / 2) * (x ^ (-(i : ℝ)) * gammaWeight k x)) : ℝ) : ℂ) *
        (t ^ i * matchingPolyCoeff B i)) (Set.Ioi 0) volume :=
      (Complex.ofRealCLM.integrable_comp (hreal.const_mul (Real.exp ((k : ℝ) / 2)))).mul_const _
    refine (hC.mono_set houter_sub).congr_fun (fun x hx => ?_) houter_meas
    have hx_pos : 0 < x := houter_sub hx
    dsimp only
    rw [centered_gammaWeight_eq k hx_pos, div_pow, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    push_cast; ring
  have hrew_outer : ∀ x ∈ outer,
      ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * matchingPoly B (t / (x : ℂ)) =
      ∑ i ∈ Finset.range (m + 1), ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i) := by
    intro x _; rw [matchingPoly_eq_sum_coeff, show k / 2 = m by dsimp [k]; omega, Finset.mul_sum]
  rw [MeasureTheory.setIntegral_congr_fun houter_meas hrew_outer,
    MeasureTheory.integral_finsetSum _ fun i hi => hint_term i hi,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hJk_pos.le]
  -- Bound each term i ∈ range (m + 1) divided by J_k!
  have hterm_le : ∀ i ∈ Finset.range (m + 1),
      J_k⁻¹ * ‖∫ x in outer, ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)‖ ≤
      (1 / ((m + 1 : ℕ) : ℝ)) * Real.exp (-((k : ℝ) / 500)) := by
    intro i hi
    have him : i ≤ m := by rw [Finset.mem_range] at hi; omega
    -- Pull out ‖t‖^i * ‖matchingPolyCoeff B i‖!
    have hpull : ‖∫ x in outer, ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)‖ ≤
        (‖t‖ ^ i * ‖matchingPolyCoeff B i‖) *
        ∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) := by
      have hint_real : IntegrableOn (fun x : ℝ => Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)))
          outer volume := by
        have h1 : IntegrableOn (fun x : ℝ => Real.exp ((k : ℝ) / 2) * (x ^ (-(i : ℝ)) * gammaWeight k x)) outer volume :=
          MeasureTheory.IntegrableOn.mono_set ((gamma_inv_moment_eq (m := m) (by omega) him).1.const_mul (Real.exp ((k : ℝ) / 2))) houter_sub
        refine h1.congr_fun (fun x hx => ?_) houter_meas
        dsimp only; rw [centered_gammaWeight_eq k (houter_sub hx)]; ring
      have hnorm_eq : ∀ x ∈ outer,
          ‖((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)‖ =
          (‖t‖ ^ i * ‖matchingPolyCoeff B i‖) *
            (Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ))) := fun x hx => by
        have hx_pos : 0 < x := houter_sub hx
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx_pos.le _)),
          norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
          div_pow, div_eq_mul_inv, show x ^ (-(i : ℝ)) = (x ^ i)⁻¹ from by rw [Real.rpow_neg hx_pos.le, Real.rpow_natCast]]
        ring
      calc ‖∫ x in outer, _‖ ≤ ∫ x in outer, ‖((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ x in outer, (‖t‖ ^ i * ‖matchingPolyCoeff B i‖) *
              (Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ))) :=
            MeasureTheory.setIntegral_congr_fun houter_meas hnorm_eq
        _ = _ := MeasureTheory.integral_const_mul _ _
    -- Bound ‖t‖^i * ‖matchingPolyCoeff B i‖ ≤ exp(ε k) * exp(-64 i)!
    have ht_coeff : ‖t‖ ^ i * ‖matchingPolyCoeff B i‖ ≤ Real.exp (ε * (k : ℝ) - 64 * (i : ℝ)) := by
      have h1 : ‖t‖ ^ i ≤ R_rad ^ i * Real.exp (-64 * (i : ℝ)) := by
        calc ‖t‖ ^ i ≤ (R_rad * Real.exp (-64)) ^ i := pow_le_pow_left₀ (norm_nonneg _) ht_le i
          _ = R_rad ^ i * (Real.exp (-64)) ^ i := mul_pow _ _ _
          _ = R_rad ^ i * Real.exp (-64 * (i : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 2; ring
      have h2 := hcoeff_bd i him
      calc ‖t‖ ^ i * ‖matchingPolyCoeff B i‖
          ≤ (R_rad ^ i * Real.exp (-64 * (i : ℝ))) * (Real.exp (ε * (k : ℝ)) / R_rad ^ i) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = Real.exp (ε * (k : ℝ) - 64 * (i : ℝ)) := by
            have hRpow : R_rad ^ i ≠ 0 := (pow_pos hR i).ne'
            rw [show R_rad ^ i * Real.exp (-64 * (i : ℝ)) * (Real.exp (ε * (k : ℝ)) / R_rad ^ i) =
              Real.exp (ε * (k : ℝ)) * Real.exp (-64 * (i : ℝ)) by field_simp [hRpow], ← Real.exp_add]
            congr 1; ring
    -- Split into Case A: i > k / 32 vs Case B: i ≤ k / 32!
    by_cases hi_big : k / 32 < i
    · -- Case A: bound outer integral by full integral = J_k * invGammaCoeff k i ≤ J_k * exp(k)!
      have hfull_le : (∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ))) ≤
          J_k * invGammaCoeff k i := by
        have hint_full : IntegrableOn (fun x : ℝ => Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)))
            (Set.Ioi 0) volume := by
          refine MeasureTheory.IntegrableOn.congr_fun
            ((gamma_inv_moment_eq (m := m) (by omega) him).1.const_mul (Real.exp ((k : ℝ) / 2)))
            (fun x hx => by rw [centered_gammaWeight_eq k (Set.mem_Ioi.mp hx)]; ring) measurableSet_Ioi
        have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            0 ≤ Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _))
            (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _)
        have hmon := MeasureTheory.setIntegral_mono_set hint_full hnn (MeasureTheory.ae_of_all _ fun _ h => houter_sub h)
        have heq_full : ∫ x in Set.Ioi (0 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) =
            J_k * invGammaCoeff k i := by
          have h1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) =
              Real.exp ((k : ℝ) / 2) * ∫ x in Set.Ioi (0 : ℝ), x ^ (-(i : ℝ)) * gammaWeight k x := by
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
            rw [centered_gammaWeight_eq k (Set.mem_Ioi.mp hx)]; ring
          have h2 : J_k = Real.exp ((k : ℝ) / 2) * ∫ x in Set.Ioi (0 : ℝ), gammaWeight k x := by
            dsimp [J_k]; rw [← MeasureTheory.integral_const_mul]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => centered_gammaWeight_eq k (Set.mem_Ioi.mp hx)
          have hmom := (gamma_inv_moment_eq (m := m) (by omega) him).2
          have hgam_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), gammaWeight k x := by
            have : 0 < Real.exp ((k : ℝ) / 2) * ∫ x in Set.Ioi (0 : ℝ), gammaWeight k x := by rw [← h2]; exact hJk_pos
            exact pos_of_mul_pos_right this (Real.exp_pos _).le
          rw [h1, h2]; dsimp only [k]; rw [← hmom, mul_assoc, mul_div_cancel₀ _ hgam_pos.ne']
        exact hmon.trans_eq heq_full
      have hterm_A : J_k⁻¹ * ‖∫ x in outer, ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)‖ ≤ Real.exp (ε * (k : ℝ) - 64 * (i : ℝ) + (k : ℝ)) := by
        calc J_k⁻¹ * ‖∫ x in outer, ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)‖
            ≤ J_k⁻¹ * ((‖t‖ ^ i * ‖matchingPolyCoeff B i‖) * (J_k * invGammaCoeff k i)) :=
              mul_le_mul_of_nonneg_left (hpull.trans (mul_le_mul_of_nonneg_left hfull_le (by positivity))) (by positivity)
          _ = (‖t‖ ^ i * ‖matchingPolyCoeff B i‖) * invGammaCoeff k i := by field_simp [hJk_pos.ne']
          _ ≤ Real.exp (ε * (k : ℝ) - 64 * (i : ℝ)) * Real.exp (k : ℝ) :=
              mul_le_mul ht_coeff (invGammaCoeff_le_exp_k m i him) (by unfold invGammaCoeff; positivity) (Real.exp_pos _).le
          _ = Real.exp (ε * (k : ℝ) - 64 * (i : ℝ) + (k : ℝ)) := (Real.exp_add _ _).symm
      refine hterm_A.trans ?_
      -- Since i > k / 32, 64 * i ≥ 2 * k, so ε * k - 64 * i + k ≤ -0.99 * k ≤ -log(m + 1) - k / 500!
      have hi_R : (k : ℝ) / 32 ≤ (i : ℝ) := by
        have hnat : k ≤ 32 * i := by omega
        have hR' : (k : ℝ) ≤ 32 * (i : ℝ) := by exact_mod_cast hnat
        linarith
      have hlog_m : ((m + 1 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) / 2) := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by dsimp [k]; exact_mod_cast (by omega : m + 1 ≤ 2 * m)
        have h2 : (k : ℝ) / 2 + 1 ≤ Real.exp ((k : ℝ) / 2) := by linarith [Real.add_one_le_exp ((k : ℝ) / 2)]
        have h3 : (k : ℝ) ≤ Real.exp ((k : ℝ) / 2) := by
          have := Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) 2
          have hk200 : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 200 ≤ k)
          norm_num at this; nlinarith
        linarith
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc Real.exp (ε * (k : ℝ) - 64 * (i : ℝ) + (k : ℝ)) * ((m + 1 : ℕ) : ℝ)
          ≤ Real.exp (ε * (k : ℝ) - 64 * (i : ℝ) + (k : ℝ)) * Real.exp ((k : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hlog_m (Real.exp_pos _).le
        _ = Real.exp (ε * (k : ℝ) - 64 * (i : ℝ) + (k : ℝ) + (k : ℝ) / 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-((k : ℝ) / 500)) := Real.exp_le_exp.mpr (by nlinarith)
    · -- Case B: i ≤ k / 32! Split outer = (0, 3/4) ∪ (5/4, ∞)!
      have hi_le : i ≤ k / 32 := not_lt.mp hi_big
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) (3 / 4)) (Set.Ioi (5 / 4 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => by simp only [Set.mem_Ioi] at h2; linarith [h1.2]
      have hint_real : IntegrableOn (fun x : ℝ => Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)))
          (Set.Ioi 0) volume :=
        MeasureTheory.IntegrableOn.congr_fun
          ((gamma_inv_moment_eq (m := m) (by omega) him).1.const_mul (Real.exp ((k : ℝ) / 2)))
          (fun x hx => by rw [centered_gammaWeight_eq k (Set.mem_Ioi.mp hx)]; ring) measurableSet_Ioi
      have hsplit_out :
          (∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ))) =
          (∫ x in Set.Ioo (0 : ℝ) (3 / 4), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ))) +
          ∫ x in Set.Ioi (5 / 4 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) :=
        MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          (hint_real.mono_set fun _ h => h.1) (hint_real.mono_set fun _ h => by simp only [Set.mem_Ioi] at h ⊢; linarith)
      -- Part B1: On (0, 3/4), x^{(k - 2i - 1)/2} exp(-k(x - 1)/2) is strictly increasing ⇒ ≤ value at 3/4 ≤ exp(-k / 200)!
      have hB1 : ∫ x in Set.Ioo (0 : ℝ) (3 / 4), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) ≤
          Real.exp (-((k : ℝ) / 200)) := by
        have hpt1 : ∀ x ∈ Set.Ioo (0 : ℝ) (3 / 4),
            Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) ≤
              Real.exp (-((k : ℝ) / 200)) := by
          intro x hx
          have hx0 : 0 < x := hx.1
          have hx34 : x < 3 / 4 := hx.2
          -- Rewrite as exp(((k - 2i - 1)/2) * log x - (k/2)(x - 1))!
          have hlog_form : Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) =
              Real.exp ((((k : ℝ) - 2 * (i : ℝ) - 1) / 2) * Real.log x - ((k : ℝ) / 2) * (x - 1)) := by
            dsimp [psiGamma]
            rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          rw [hlog_form]
          refine Real.exp_le_exp.mpr ?_
          -- Since log(x / (3/4)) ≤ x / (3/4) - 1 = (4/3)(x - 3/4), we have log x ≤ log(3/4) + (4/3)(x - 3/4)!
          have hlog_tan : Real.log x ≤ Real.log (3 / 4) + (4 / 3 : ℝ) * (x - 3 / 4) := by
            have h1 := Real.log_le_sub_one_of_pos (show 0 < x / (3 / 4) by positivity)
            rw [Real.log_div hx0.ne' (by norm_num)] at h1; linarith
          have hcoef_pos : 0 ≤ ((k : ℝ) - 2 * (i : ℝ) - 1) / 2 := by
            have : 32 * i ≤ k := by omega
            have hR' : 32 * (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
            have hk200 : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 200 ≤ k)
            linarith
          have hstep1 := mul_le_mul_of_nonneg_left hlog_tan hcoef_pos
          -- Slope in (x - 3/4) is ((k - 2i - 1)/2)*(4/3) - k/2 = (2/3 - 1/2)k - (4/3)i - 2/3 ≥ (1/6 - 1/24)k - 2/3 > 0!
          -- Since x - 3/4 < 0, the (x - 3/4) term is ≤ 0!
          have hslope : 0 ≤ (((k : ℝ) - 2 * (i : ℝ) - 1) / 2) * (4 / 3 : ℝ) - (k : ℝ) / 2 := by
            have : 32 * i ≤ k := by omega
            have hR' : 32 * (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
            have hk200 : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 200 ≤ k)
            linarith
          have hdrop : (((k : ℝ) - 2 * (i : ℝ) - 1) / 2) * ((4 / 3 : ℝ) * (x - 3 / 4)) - ((k : ℝ) / 2) * (x - 1) ≤
              ((k : ℝ) / 2) * (1 / 4 : ℝ) := by
            have hrew : (((k : ℝ) - 2 * (i : ℝ) - 1) / 2) * ((4 / 3 : ℝ) * (x - 3 / 4)) - ((k : ℝ) / 2) * (x - 1) =
                ((((k : ℝ) - 2 * (i : ℝ) - 1) / 2) * (4 / 3 : ℝ) - (k : ℝ) / 2) * (x - 3 / 4) + ((k : ℝ) / 2) * (1 / 4 : ℝ) := by ring
            rw [hrew]; nlinarith
          -- Bound log(3/4) ≤ -1/4 - 1/32 = -9/32 (from log(1 - u) ≤ -u - u^2/2? Even simpler: (4/3) = 1 + 1/3, exp(2/7) < 4/3?
          -- Check: 1 + 2/7 + (2/7)^2/2 + ... = 1 + 0.2857 + 0.0408 + 0.0039 = 1.3304 < 4/3 = 1.3333!
          -- Wait: even simpler! exp(x) ≤ 1 / (1 - x) for x < 1: wait for x = 1/4, exp(1/4) ≤ 1/(1 - 1/4) = 4/3 gives log(4/3) ≥ 1/4,
          -- and we need slightly sharper: (4/3) > exp(0.287) because 1 - 0.287 + 0.287^2/2 = 0.75418 > 3/4!
          -- Wait: exp(-u) ≤ 1 - u + u^2/2 for u ≥ 0! Check u = 0.28: 1 - 0.28 + 0.0392 = 0.7592 > 0.75; u = 0.285: 1 - 0.285 + 0.0406125 = 0.7556;
          -- No! We want exp(-u) ≥ 3/4? No, we want log(3/4) ≤ -0.287, i.e., 3/4 ≤ exp(-0.287), i.e., exp(0.287) ≤ 4/3!
          -- For 0 ≤ u ≤ 1: exp(u) ≤ 1 + u + u^2/2 + u^3/3! Wait: (1 - u/2) * exp(u/2) ≤ 1?
          -- Use `Real.log_le_sub_one_of_pos` on (3/4)^4 = 81/256 < 1/3?! Wait: (3/4)^3 = 27/64!
          -- CHECK: Real.log ((3/4)^2) = 2 * log(3/4), and (3/4)^2 = 9/16, log(9/16) ≤ 9/16 - 1 = -7/16 = -0.4375 ⇒ log(3/4) ≤ -7/32 = -0.21875? Too weak (need < -0.25)!
          -- CHECK: log(3/4) = -log(4/3)! For any x > 0, log(1 + y) ≥ y - y^2 / 2?
          -- Prove in 3 lines: for t ∈ [0, 1/3], 1/(1 + t) ≥ 1 - t, so log(4/3) = ∫_0^{1/3} 1/(1+t) dt ≥ 1/3 - 1/18 = 5/18 = 0.2777...!!
          have hlog34 : Real.log (3 / 4 : ℝ) ≤ -(5 / 18 : ℝ) := by
            have h1 : Real.log (4 / 3 : ℝ) ≥ 5 / 18 := by
              have hFTC : ∫ t in (1 : ℝ)..(4 / 3), t⁻¹ = Real.log (4 / 3) := by
                have h := integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4 / 3)
                rw [div_one] at h; exact h
              have hlo : ∀ t ∈ Set.uIcc (1 : ℝ) (4 / 3), 2 - t ≤ t⁻¹ := fun t ht => by
                have ht' : t ∈ Set.Icc (1 : ℝ) (4 / 3) := by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4 / 3)] using ht
                have hpos : 0 < t := by linarith [ht'.1]
                rw [← mul_le_mul_iff_left₀ hpos, inv_mul_cancel₀ hpos.ne']
                nlinarith [sq_nonneg (t - 1)]
              have hint1 : IntervalIntegrable (fun t : ℝ => 2 - t) volume 1 (4 / 3) :=
                (continuous_const.sub continuous_id).intervalIntegrable _ _
              have hint2 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 (4 / 3) :=
                ContinuousOn.intervalIntegrable fun t ht => by
                  have ht' : t ∈ Set.Icc (1 : ℝ) (4 / 3) := by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4 / 3)] using ht
                  exact (continuousAt_inv₀ (by linarith [ht'.1])).continuousWithinAt
              have hmon := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 4 / 3) hint1 hint2
                (fun t ht => hlo t (by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4 / 3)] using ht))
              have heval : ∫ t in (1 : ℝ)..(4 / 3), (2 - t) = 5 / 18 := by
                have hd : ∀ t ∈ Set.uIcc (1 : ℝ) (4 / 3), HasDerivAt (fun s : ℝ => 2 * s - s ^ 2 / 2) (2 - t) t := fun t _ => by
                  have h1 := (hasDerivAt_id t).const_mul (2 : ℝ)
                  have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
                  exact (h1.sub h2).congr_deriv (by ring)
                have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1
                rw [h]; norm_num
              linarith
            have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
              rw [← Real.log_inv]; norm_num
            linarith
          have hval : (((k : ℝ) - 2 * (i : ℝ) - 1) / 2) * Real.log (3 / 4) + ((k : ℝ) / 2) * (1 / 4 : ℝ) ≤ -((k : ℝ) / 200) := by
            have : 32 * i ≤ k := by omega
            have hR' : 32 * (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
            have hk2M : (2000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
            have hmul := mul_le_mul_of_nonneg_left hlog34 hcoef_pos
            nlinarith
          linarith
        have hconst_int : IntegrableOn (fun _ : ℝ => Real.exp (-((k : ℝ) / 200))) (Set.Ioo (0 : ℝ) (3 / 4)) volume :=
          integrableOn_const
        have hmon := MeasureTheory.setIntegral_mono_on (hint_real.mono_set fun (_ : ℝ) (h : _ ∈ Set.Ioo (0 : ℝ) (3 / 4)) => h.1) hconst_int
          measurableSet_Ioo hpt1
        have heval : ∫ _x in Set.Ioo (0 : ℝ) (3 / 4), Real.exp (-((k : ℝ) / 200)) = (3 / 4 : ℝ) * Real.exp (-((k : ℝ) / 200)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num)]; ring
        linarith [Real.exp_pos (-((k : ℝ) / 200))]
      -- Part B2: On (5/4, ∞), x^{-i} ≤ 1, x^{-1/2} ≤ 1, and ψ(x) ≤ -1/100 - (x - 5/4)/10!
      have hB2 : ∫ x in Set.Ioi (5 / 4 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) ≤
          Real.exp (-((k : ℝ) / 100)) := by
        -- First prove log(5/4) ≤ 1/4 - 1/40 = 9/40 via ∫_1^{5/4} 1/t dt ≤ ∫_1^{5/4} (1 - (t - 1) + (t - 1)^2) dt!
        have hlog54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 - 1 / 40 := by
          have hFTC : ∫ t in (1 : ℝ)..(5 / 4), t⁻¹ = Real.log (5 / 4) := by
            have h := integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 5 / 4)
            rw [div_one] at h; exact h
          have hhi : ∀ t ∈ Set.Icc (1 : ℝ) (5 / 4), t⁻¹ ≤ 1 - (t - 1) + (t - 1) ^ 2 := fun t ht => by
            have hpos : 0 < t := by linarith [ht.1]
            rw [← mul_le_mul_iff_left₀ hpos, inv_mul_cancel₀ hpos.ne']
            have hcube : 0 ≤ (t - 1) ^ 3 := pow_nonneg (by linarith [ht.1]) 3
            linarith [show t * (1 - (t - 1) + (t - 1) ^ 2) = 1 + (t - 1) ^ 3 by ring]
          have hint1 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 (5 / 4) :=
            ContinuousOn.intervalIntegrable fun t ht => by
              have ht' : t ∈ Set.Icc (1 : ℝ) (5 / 4) := by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5 / 4)] using ht
              exact (continuousAt_inv₀ (by linarith [ht'.1])).continuousWithinAt
          have hint2 : IntervalIntegrable (fun t : ℝ => 1 - (t - 1) + (t - 1) ^ 2) volume 1 (5 / 4) := by
            exact (by fun_prop : Continuous fun t : ℝ => 1 - (t - 1) + (t - 1) ^ 2).intervalIntegrable _ _
          have hmon := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 5 / 4) hint1 hint2 hhi
          have heval : ∫ t in (1 : ℝ)..(5 / 4), (1 - (t - 1) + (t - 1) ^ 2) = 1 / 4 - 1 / 32 + 1 / 192 := by
            have hd : ∀ t ∈ Set.uIcc (1 : ℝ) (5 / 4),
                HasDerivAt (fun s : ℝ => (s - 1) - (s - 1) ^ 2 / 2 + (s - 1) ^ 3 / 3) (1 - (t - 1) + (t - 1) ^ 2) t := fun t _ => by
              have hs : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
              have h2 := ((hasDerivAt_pow 2 (t - 1)).comp t hs).div_const 2
              have h3 := ((hasDerivAt_pow 3 (t - 1)).comp t hs).div_const 3
              exact ((hs.sub h2).add h3).congr_deriv (by ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]; norm_num
          linarith
        have hdom_int : IntegrableOn (fun x : ℝ => Real.exp (-((k : ℝ) / 100) - (x - 5 / 4))) (Set.Ioi (5 / 4)) volume := by
          have h1 := (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (5 / 4)).const_mul
            (Real.exp (-((k : ℝ) / 100) + 5 / 4))
          refine MeasureTheory.IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioi
          rw [← Real.exp_add]; congr 1; ring
        have hpt2 : ∀ x ∈ Set.Ioi (5 / 4 : ℝ),
            Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) ≤
              Real.exp (-((k : ℝ) / 100) - (x - 5 / 4)) := by
          intro x hx
          have hx54 : 5 / 4 < x := Set.mem_Ioi.mp hx
          have hx1 : 1 ≤ x := by linarith
          have hlog_tan : Real.log x ≤ Real.log (5 / 4) + (4 / 5 : ℝ) * (x - 5 / 4) := by
            have h1 := Real.log_le_sub_one_of_pos (show 0 < x / (5 / 4) by positivity)
            rw [Real.log_div (by linarith) (by norm_num)] at h1; linarith
          have hpsi_le : psiGamma x ≤ -(1 / 80 : ℝ) - (1 / 10 : ℝ) * (x - 5 / 4) := by
            dsimp [psiGamma]; linarith
          have hkx_le : (k : ℝ) * psiGamma x ≤ -((k : ℝ) / 100) - (x - 5 / 4) := by
            have hk200 : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 200 ≤ k)
            nlinarith
          have hx_sq : x ^ (-(1 / 2 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by linarith), inv_le_one_iff₀]; right; exact Real.one_le_rpow hx1 (by norm_num)
          have hx_i : x ^ (-(i : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by linarith), inv_le_one_iff₀]; right; exact Real.one_le_rpow hx1 (Nat.cast_nonneg _)
          calc Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ))
              ≤ Real.exp ((k : ℝ) * psiGamma x) * 1 * 1 := by gcongr
            _ ≤ Real.exp (-((k : ℝ) / 100) - (x - 5 / 4)) := by rw [mul_one, mul_one]; exact Real.exp_le_exp.mpr hkx_le
        have hmon := MeasureTheory.setIntegral_mono_on (hint_real.mono_set fun _ h => by simp only [Set.mem_Ioi] at h ⊢; linarith)
          hdom_int measurableSet_Ioi hpt2
        have heval : ∫ x in Set.Ioi (5 / 4 : ℝ), Real.exp (-((k : ℝ) / 100) - (x - 5 / 4)) = Real.exp (-((k : ℝ) / 100)) := by
          have hrew : Set.EqOn (fun x : ℝ => Real.exp (-((k : ℝ) / 100) - (x - 5 / 4)))
              (fun x : ℝ => Real.exp (-((k : ℝ) / 100) + 5 / 4) * Real.exp ((-1 : ℝ) * x)) (Set.Ioi (5 / 4)) := by
            intro x _; dsimp only; rw [← Real.exp_add]; congr 1; ring
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hrew, MeasureTheory.integral_const_mul,
            integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (5 / 4), neg_div_neg_eq, div_one, ← Real.exp_add]
          congr 1; ring
        linarith
      -- Combine B1 + B2 with J_k⁻¹ ≤ 4 √k and ht_coeff ≤ exp(ε k)!
      have hJk_inv : J_k⁻¹ ≤ 4 * Real.sqrt (k : ℝ) := by
        rw [inv_le_comm₀ hJk_pos (by positivity)]
        have : (4 * Real.sqrt (k : ℝ))⁻¹ = (1 / 4 : ℝ) / Real.sqrt (k : ℝ) := by ring
        rw [this]; exact hJk_lo
      have hsum_B : (∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ))) ≤
          2 * Real.exp (-((k : ℝ) / 200)) := by
        rw [hsplit_out]
        have h1 : Real.exp (-((k : ℝ) / 100)) ≤ Real.exp (-((k : ℝ) / 200)) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have ht_le_eps : Real.exp (ε * (k : ℝ) - 64 * (i : ℝ)) ≤ Real.exp (ε * (k : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
      have hterm_B : J_k⁻¹ * ‖∫ x in outer, ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)‖ ≤ (8 * Real.sqrt (k : ℝ)) * Real.exp (ε * (k : ℝ) - (k : ℝ) / 200) := by
        calc J_k⁻¹ * ‖∫ x in outer, ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((t / (x : ℂ)) ^ i * matchingPolyCoeff B i)‖
            ≤ (4 * Real.sqrt (k : ℝ)) * (Real.exp (ε * (k : ℝ)) * (2 * Real.exp (-((k : ℝ) / 200)))) :=
              mul_le_mul hJk_inv (hpull.trans (mul_le_mul (ht_coeff.trans ht_le_eps) hsum_B
                (MeasureTheory.setIntegral_nonneg houter_meas fun x hx =>
                  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (houter_sub hx).le _))
                    (Real.rpow_nonneg (houter_sub hx).le _)) (Real.exp_pos _).le))
                (norm_nonneg _) (by positivity)
          _ = (8 * Real.sqrt (k : ℝ)) * Real.exp (ε * (k : ℝ) - (k : ℝ) / 200) := by
              rw [show ε * (k : ℝ) - (k : ℝ) / 200 = ε * (k : ℝ) + -((k : ℝ) / 200) by ring, Real.exp_add]; ring
      refine hterm_B.trans ?_
      -- Show (m + 1) * (8 √k) ≤ exp(k / 1000) for k ≥ 2000000!
      have hpoly_exp : ((m + 1 : ℕ) : ℝ) * (8 * Real.sqrt (k : ℝ)) ≤ Real.exp ((k : ℝ) / 1000) := by
        have hk2M : (2000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by dsimp [k]; exact_mod_cast (by omega : m + 1 ≤ 2 * m)
        have hsk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        have hstep : 8 * (k : ℝ) ^ 2 ≤ Real.exp ((k : ℝ) / 1000) := by
          have hexp5 := Real.pow_div_factorial_le_exp ((k : ℝ) / 1000) (by positivity) 5
          have hfac5 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num
          rw [hfac5] at hexp5
          have hpoly5 : 8 * (k : ℝ) ^ 2 ≤ ((k : ℝ) / 1000) ^ 5 / 120 := by
            have hk_cu : (8000000000000000000 : ℝ) ≤ (k : ℝ) ^ 3 := by
              have hsq : (4000000000000 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
              nlinarith
            have h1 : (960000000000000000 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
            have h2 : ((k : ℝ) / 1000) ^ 5 / 120 = (k : ℝ) ^ 3 * (k : ℝ) ^ 2 / 120000000000000000 := by ring
            rw [h2]; linarith
          exact hpoly5.trans hexp5
        calc ((m + 1 : ℕ) : ℝ) * (8 * Real.sqrt (k : ℝ)) ≤ (k : ℝ) * (8 * (k : ℝ)) := by gcongr
          _ = 8 * (k : ℝ) ^ 2 := by ring
          _ ≤ Real.exp ((k : ℝ) / 1000) := hstep
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc 8 * Real.sqrt (k : ℝ) * Real.exp (ε * (k : ℝ) - (k : ℝ) / 200) * ((m + 1 : ℕ) : ℝ)
          = (((m + 1 : ℕ) : ℝ) * (8 * Real.sqrt (k : ℝ))) * Real.exp (ε * (k : ℝ) - (k : ℝ) / 200) := by ring
        _ ≤ Real.exp ((k : ℝ) / 1000) * Real.exp (ε * (k : ℝ) - (k : ℝ) / 200) :=
            mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) / 1000 + (ε * (k : ℝ) - (k : ℝ) / 200)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-((k : ℝ) / 500)) := Real.exp_le_exp.mpr (by nlinarith)
  calc J_k⁻¹ * ‖∑ i ∈ Finset.range (m + 1), ∫ x in outer, _‖
      ≤ J_k⁻¹ * ∑ i ∈ Finset.range (m + 1), ‖∫ x in outer, _‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ i ∈ Finset.range (m + 1), (J_k⁻¹ * ‖∫ x in outer, _‖) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i ∈ Finset.range (m + 1), ((1 / ((m + 1 : ℕ) : ℝ)) * Real.exp (-((k : ℝ) / 500))) :=
        Finset.sum_le_sum hterm_le
    _ = Real.exp (-((k : ℝ) / 500)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm_ne]

/-! ### Part 3: Complex Saddle Point & Steepest-Descent Laplace Evaluation on `[3/4, 5/4]` -/

/-- Complex prefactor `x^{-1/2} = exp(-(1/2) log x)` (holomorphic on `Re x > 0`). -/
noncomputable def invSqrtC (x : ℂ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * Complex.log x)

lemma psiGammaC_ofReal {x : ℝ} (hx : 0 < x) :
    psiGammaC (x : ℂ) = ((psiGamma x : ℝ) : ℂ) := by
  simp only [psiGammaC, psiGamma, ← Complex.ofReal_log hx.le]
  push_cast; ring

lemma invSqrtC_ofReal {x : ℝ} (hx : 0 < x) :
    invSqrtC (x : ℂ) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [invSqrtC, Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.ofReal_log hx.le]
  congr 1; push_cast; ring

lemma mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

lemma re_pos_of_mem_ball_one {z : ℂ} {r : ℝ} (hr : r < 1) (hz : z ∈ Metric.ball (1 : ℂ) r) :
    0 < z.re := by
  have h1 : ‖z - 1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h2 := Complex.abs_re_le_norm (z - 1)
  have h3 : (z - 1).re = z.re - 1 := by simp
  rw [h3] at h2
  linarith [(abs_le.mp (h2.trans h1.le)).1]

lemma hasDerivAt_psiGammaC {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt psiGammaC ((1 / 2 : ℂ) * (z⁻¹ - 1)) z := by
  have hslit : z ∈ Complex.slitPlane := mem_slitPlane_of_re_pos hz
  have h1 : HasDerivAt (fun w : ℂ => Complex.log w - w + 1) (z⁻¹ - 1) z :=
    (((Complex.hasDerivAt_log hslit).sub (hasDerivAt_id z)).add (hasDerivAt_const z 1)).congr_deriv (by ring)
  exact h1.const_mul (1 / 2 : ℂ)

lemma hasDerivAt_psiGammaC_deriv {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) * (w⁻¹ - 1)) (-(1 / 2 : ℂ) * z⁻¹ ^ 2) z := by
  have hne : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
  have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hne
  have h1 : HasDerivAt (fun w : ℂ => (1 / 2 : ℂ) * (w⁻¹ - 1)) ((1 / 2 : ℂ) * (-(z ^ 2)⁻¹ - 0)) z :=
    (hinv.sub (hasDerivAt_const z 1)).const_mul (1 / 2 : ℂ)
  exact h1.congr_deriv (by rw [inv_pow]; ring)

lemma hasDerivAt_psiGammaC_deriv2 {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => -(1 / 2 : ℂ) * w⁻¹ ^ 2) (z⁻¹ ^ 3) z := by
  have hne : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
  have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hne
  have hsq : HasDerivAt (fun w : ℂ => w⁻¹ ^ 2) (2 * z⁻¹ * (-(z ^ 2)⁻¹)) z :=
    (hinv.pow 2).congr_deriv (by ring)
  exact (hsq.const_mul (-(1 / 2 : ℂ))).congr_deriv (by field_simp [hne])

lemma hasDerivAt_invSqrtC {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt invSqrtC (-(1 / 2 : ℂ) * z⁻¹ * invSqrtC z) z := by
  have hslit : z ∈ Complex.slitPlane := mem_slitPlane_of_re_pos hz
  have h1 : HasDerivAt (fun w : ℂ => -(1 / 2 : ℂ) * Complex.log w) (-(1 / 2 : ℂ) * z⁻¹) z :=
    (Complex.hasDerivAt_log hslit).const_mul (-(1 / 2 : ℂ))
  exact (h1.cexp).congr_deriv (by unfold invSqrtC; ring)

/-- Exact 2nd-order Taylor remainder by FTC on a real interval `[0, s]`. -/
lemma taylor2_integral_rem {f f' f'' : ℝ → ℂ} {s : ℝ}
    (hf : ∀ u ∈ Set.uIcc 0 s, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.uIcc 0 s, HasDerivAt f' (f'' u) u)
    (hf'' : ContinuousOn f'' (Set.uIcc 0 s)) :
    f s - f 0 - (s : ℂ) * f' 0 = ∫ u in (0 : ℝ)..s, ((s - u : ℝ) : ℂ) * f'' u := by
  let g : ℝ → ℂ := fun u => f u + ((s - u : ℝ) : ℂ) * f' u
  have hg : ∀ u ∈ Set.uIcc 0 s, HasDerivAt g (((s - u : ℝ) : ℂ) * f'' u) u := fun u hu => by
    have hsu : HasDerivAt (fun t : ℝ => ((s - t : ℝ) : ℂ)) (-1 : ℂ) u := by
      have h1 : HasDerivAt (fun t : ℝ => s - t) (-1 : ℝ) u :=
        ((hasDerivAt_id u).const_sub s).congr_deriv (by ring)
      exact h1.ofReal_comp.congr_deriv (by simp)
    have hmul := hsu.mul (hf' u hu)
    exact ((hf u hu).add hmul).congr_deriv (by ring)
  have hcont : ContinuousOn (fun u : ℝ => ((s - u : ℝ) : ℂ) * f'' u) (Set.uIcc 0 s) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.mul hf''
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hcont.intervalIntegrable
  rw [hFTC]
  dsimp [g]; simp; ring

/-- Exact 3rd-order Taylor remainder by FTC on a real interval `[0, s]`. -/
lemma taylor3_integral_rem {f f' f'' f''' : ℝ → ℂ} {s : ℝ}
    (hf : ∀ u ∈ Set.uIcc 0 s, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.uIcc 0 s, HasDerivAt f' (f'' u) u)
    (hf'' : ∀ u ∈ Set.uIcc 0 s, HasDerivAt f'' (f''' u) u)
    (hf''' : ContinuousOn f''' (Set.uIcc 0 s)) :
    f s - f 0 - (s : ℂ) * f' 0 - ((s ^ 2 / 2 : ℝ) : ℂ) * f'' 0 =
      ∫ u in (0 : ℝ)..s, (((s - u) ^ 2 / 2 : ℝ) : ℂ) * f''' u := by
  let g : ℝ → ℂ := fun u =>
    f u + ((s - u : ℝ) : ℂ) * f' u + (((s - u) ^ 2 / 2 : ℝ) : ℂ) * f'' u
  have hg : ∀ u ∈ Set.uIcc 0 s, HasDerivAt g ((((s - u) ^ 2 / 2 : ℝ) : ℂ) * f''' u) u := fun u hu => by
    have hsu : HasDerivAt (fun t : ℝ => s - t) (-1 : ℝ) u :=
      ((hasDerivAt_id u).const_sub s).congr_deriv (by ring)
    have hsuC : HasDerivAt (fun t : ℝ => ((s - t : ℝ) : ℂ)) (-1 : ℂ) u :=
      hsu.ofReal_comp.congr_deriv (by simp)
    have hsu2 : HasDerivAt (fun t : ℝ => (s - t) ^ 2 / 2) (-(s - u)) u := by
      have hp := (hsu.pow 2).div_const 2
      exact hp.congr_deriv (by ring)
    have hsu2C : HasDerivAt (fun t : ℝ => (((s - t) ^ 2 / 2 : ℝ) : ℂ)) (-((s - u : ℝ) : ℂ)) u :=
      hsu2.ofReal_comp.congr_deriv (by simp)
    exact (((hf u hu).add (hsuC.mul (hf' u hu))).add (hsu2C.mul (hf'' u hu))).congr_deriv (by ring)
  have hcont : ContinuousOn (fun u : ℝ => (((s - u) ^ 2 / 2 : ℝ) : ℂ) * f''' u) (Set.uIcc 0 s) :=
    (Complex.continuous_ofReal.comp (((continuous_const.sub continuous_id).pow 2).div_const 2)).continuousOn.mul hf'''
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hcont.intervalIntegrable
  rw [hFTC]
  dsimp [g]; simp; ring

/-- Complex exponential first-order perturbation bound: for `‖w‖ ≤ 1/2`, `‖exp w - 1‖ ≤ 2 * ‖w‖`. -/
lemma norm_cexp_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := by
  have hFTC : Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      exact (h1.cexp).congr_deriv (by ring)
    have hcont : Continuous (fun t : ℝ => w * Complex.exp ((t : ℂ) * w)) := by fun_prop
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)).symm
  rw [hFTC]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ 2 * ‖w‖ := fun t ht => by
    have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ 1 / 2 := by
      calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
        _ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1.le]
        _ ≤ 1 * (1 / 2) := mul_le_mul ht'.2 hw (norm_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have hexp : Real.exp ((t : ℂ) * w).re ≤ 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq := Real.exp_one_lt_d9
        have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.exp_le_exp.mpr hre).trans h1
    nlinarith [norm_nonneg w]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2 * ‖w‖) hpt

/-- Cauchy bounds on `deriv h`, `iteratedDeriv 2 h`, `iteratedDeriv 3 h` on `closedBall 1 (1/4)`
    from `‖h z‖ ≤ ε` on `closedBall 1 (1/2)`. -/
lemma cauchy_deriv_bounds_ball1 {h : ℂ → ℂ} {ε : ℝ} (_hε : 0 ≤ ε)
    (hh_diff : DifferentiableOn ℂ h (Metric.ball (1 : ℂ) (3 / 4)))
    (hh_bd : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2), ‖h z‖ ≤ ε) :
    ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 4),
      ‖deriv h z‖ ≤ 4 * ε ∧ ‖iteratedDeriv 2 h z‖ ≤ 32 * ε ∧ ‖iteratedDeriv 3 h z‖ ≤ 384 * ε := by
  intro z hz
  have hsub : Metric.closedBall z (1 / 4) ⊆ Metric.closedBall (1 : ℂ) (1 / 2) := fun w hw => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz hw ⊢
    calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hw hz
      _ = 1 / 2 := by norm_num
  have hsub_open : Metric.closedBall z (1 / 4) ⊆ Metric.ball (1 : ℂ) (3 / 4) := fun w hw => by
    have h1 := hsub hw
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hdc : DiffContOnCl ℂ h (Metric.ball z (1 / 4)) :=
    hh_diff.diffContOnCl_ball hsub_open
  have hsph : ∀ w ∈ Metric.sphere z (1 / 4), ‖h w‖ ≤ ε := fun w hw =>
    hh_bd w (hsub (Metric.sphere_subset_closedBall hw))
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := 1) (c := z) (R := 1 / 4) (C := ε)
    (by norm_num) hdc hsph
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := 2) (c := z) (R := 1 / 4) (C := ε)
    (by norm_num) hdc hsph
  have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := 3) (c := z) (R := 1 / 4) (C := ε)
    (by norm_num) hdc hsph
  rw [iteratedDeriv_one] at h1
  refine ⟨?_, ?_, ?_⟩
  · simpa [Nat.factorial] using h1.trans (le_of_eq (by norm_num; ring))
  · simpa [Nat.factorial] using h2.trans (le_of_eq (by norm_num; ring))
  · simpa [Nat.factorial] using h3.trans (le_of_eq (by norm_num; ring))

/-- **Existence and Uniqueness of the Complex Saddle Point `x_*`** via Picard iteration of
    `T(x) = 1 + 2 x h'(x)` on `closedBall 1 (1 / 8)`. -/
lemma exists_unique_saddle_point {h : ℂ → ℂ} {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 10000)
    (hh_diff : DifferentiableOn ℂ h (Metric.ball (1 : ℂ) (3 / 4)))
    (hh_bd : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2), ‖h z‖ ≤ ε) :
    ∃ x_star ∈ Metric.closedBall (1 : ℂ) (1 / 8),
      x_star = 1 + 2 * x_star * deriv h x_star ∧
      ‖x_star - 1‖ ≤ 9 * ε ∧
      (1 / 2 : ℂ) * (x_star⁻¹ - 1) + deriv h x_star = 0 ∧
      ∀ y ∈ Metric.closedBall (1 : ℂ) (1 / 8), y = 1 + 2 * y * deriv h y → y = x_star := by
  let T : ℂ → ℂ := fun x => 1 + 2 * x * deriv h x
  have hcb := cauchy_deriv_bounds_ball1 hε_nn hh_diff hh_bd
  have hS_sub : Metric.closedBall (1 : ℂ) (1 / 8) ⊆ Metric.closedBall (1 : ℂ) (1 / 4) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hT_self : ∀ x ∈ Metric.closedBall (1 : ℂ) (1 / 8), ‖T x - 1‖ ≤ 9 * ε := fun x hx => by
    have hxn : ‖x‖ ≤ 9 / 8 := by
      have h1 : ‖x - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have := norm_add_le (x - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have hd := (hcb x (hS_sub hx)).1
    dsimp [T]; rw [add_sub_cancel_left, norm_mul, norm_mul]
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2n]
    calc 2 * ‖x‖ * ‖deriv h x‖ ≤ 2 * (9 / 8) * (4 * ε) := by gcongr
      _ = 9 * ε := by ring
  have hT_mem : ∀ x ∈ Metric.closedBall (1 : ℂ) (1 / 8), T x ∈ Metric.closedBall (1 : ℂ) (1 / 8) := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hT_self x hx).trans (by linarith)
  -- T is a (1/2)-contraction on closedBall 1 (1/8) since ‖T' x‖ = ‖2 h' x + 2 x h'' x‖ ≤ 80 ε ≤ 1/2!
  have hT_lip : ∀ x ∈ Metric.closedBall (1 : ℂ) (1 / 8), ∀ y ∈ Metric.closedBall (1 : ℂ) (1 / 8),
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hdh_diff : DifferentiableOn ℂ (deriv h) (Metric.ball (1 : ℂ) (3 / 4)) :=
      hh_diff.deriv Metric.isOpen_ball
    have hT_diff : DifferentiableOn ℂ T (Metric.ball (1 : ℂ) (3 / 4)) :=
      (differentiableOn_const 1).add (((differentiableOn_const 2).mul differentiableOn_id).mul hdh_diff)
    have hconv : Convex ℝ (Metric.closedBall (1 : ℂ) (1 / 8)) := convex_closedBall 1 (1 / 8)
    have hT'_bd : ∀ w ∈ Metric.closedBall (1 : ℂ) (1 / 8), ‖deriv T w‖ ≤ 1 / 2 := fun w hw => by
      have hw_open : w ∈ Metric.ball (1 : ℂ) (3 / 4) := by
        have h1 : ‖w - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hd1 : HasDerivAt (deriv h) (iteratedDeriv 2 h w) w := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw_open)).hasDerivAt
      have hdT : HasDerivAt T (2 * deriv h w + 2 * w * iteratedDeriv 2 h w) w := by
        have hm : HasDerivAt (fun u : ℂ => 2 * u) 2 w := by
          simpa using (hasDerivAt_id w).const_mul (2 : ℂ)
        exact ((hasDerivAt_const w (1 : ℂ)).add (hm.mul hd1)).congr_deriv (by ring)
      rw [hdT.deriv]
      have hwn : ‖w‖ ≤ 9 / 8 := by
        have h1 : ‖w - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have := norm_add_le (w - 1) 1
        rw [sub_add_cancel, norm_one] at this; linarith
      have ⟨hd_bd, hd2_bd, _⟩ := hcb w (hS_sub hw)
      calc ‖2 * deriv h w + 2 * w * iteratedDeriv 2 h w‖
          ≤ ‖2 * deriv h w‖ + ‖2 * w * iteratedDeriv 2 h w‖ := norm_add_le _ _
        _ = 2 * ‖deriv h w‖ + 2 * ‖w‖ * ‖iteratedDeriv 2 h w‖ := by
            rw [norm_mul, norm_mul, norm_mul]; norm_num
        _ ≤ 2 * (4 * ε) + 2 * (9 / 8) * (32 * ε) := by gcongr
        _ = 80 * ε := by ring
        _ ≤ 1 / 2 := by linarith
    have hsub_ball : Metric.closedBall (1 : ℂ) (1 / 8) ⊆ Metric.ball (1 : ℂ) (3 / 4) := fun w hw => by
      have h1 : ‖w - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    exact hconv.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hT_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub_ball hw)))
      hT'_bd hy hx
  -- Picard sequence x_0 = 1, x_{n+1} = T x_n!
  let seq : ℕ → ℂ := fun n => Nat.rec (1 : ℂ) (fun _ x => T x) n
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.closedBall (1 : ℂ) (1 / 8) := by
    intro n; induction n with
    | zero => exact Metric.mem_closedBall_self (by norm_num)
    | succ n ih => exact hT_mem (seq n) ih
  have hseq_step : ∀ n : ℕ, ‖seq (n + 1) - seq n‖ ≤ (1 / 2 : ℝ) ^ n * (9 * ε) := by
    intro n; induction n with
    | zero => simpa [seq] using hT_self 1 (Metric.mem_closedBall_self (by norm_num))
    | succ n ih =>
      calc ‖seq (n + 2) - seq (n + 1)‖ = ‖T (seq (n + 1)) - T (seq n)‖ := rfl
        _ ≤ (1 / 2 : ℝ) * ‖seq (n + 1) - seq n‖ := hT_lip _ (hseq_mem (n + 1)) _ (hseq_mem n)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (9 * ε)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * (9 * ε) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq seq := by
    refine cauchySeq_of_le_geometric (1 / 2) (9 * ε) (by norm_num) fun n => ?_
    simpa [dist_eq_norm, norm_sub_rev, mul_comm] using hseq_step n
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_mem : x_star ∈ Metric.closedBall (1 : ℂ) (1 / 8) :=
    Metric.isClosed_closedBall.mem_of_tendsto hx_lim (Filter.Eventually.of_forall hseq_mem)
  have hT_cont : ContinuousAt T x_star := by
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have h1 : ∃ r > 0, Metric.ball x_star r ⊆ Metric.closedBall (1 : ℂ) (1 / 8) ∨ True := ⟨1, zero_lt_one, Or.inr trivial⟩
    -- Directly from DifferentiableOn on ball 1 (3/4)!
    have hdh_diff : DifferentiableOn ℂ (deriv h) (Metric.ball (1 : ℂ) (3 / 4)) :=
      hh_diff.deriv Metric.isOpen_ball
    have hT_diff : DifferentiableOn ℂ T (Metric.ball (1 : ℂ) (3 / 4)) :=
      (differentiableOn_const 1).add (((differentiableOn_const 2).mul differentiableOn_id).mul hdh_diff)
    have hx_ball : x_star ∈ Metric.ball (1 : ℂ) (3 / 4) := by
      have h1 : ‖x_star - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_mem
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    exact (Metric.continuousAt_iff.mp
      (hT_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).continuousAt) δ hδ
  have hfix : x_star = T x_star := by
    have h1 : Filter.Tendsto (fun n => seq (n + 1)) Filter.atTop (nhds x_star) :=
      hx_lim.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n => T (seq n)) Filter.atTop (nhds (T x_star)) :=
      hT_cont.tendsto.comp hx_lim
    exact tendsto_nhds_unique h1 h2
  have hdist : ‖x_star - 1‖ ≤ 9 * ε := by
    rw [hfix]; exact hT_self x_star hx_mem
  have hderiv0 : (1 / 2 : ℂ) * (x_star⁻¹ - 1) + deriv h x_star = 0 := by
    have hne : x_star ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hdist; linarith
    have h1 : x_star - 1 = 2 * x_star * deriv h x_star := by linear_combination hfix
    have h2 : 1 - x_star + 2 * x_star * deriv h x_star = 0 := by linear_combination -h1
    calc (1 / 2 : ℂ) * (x_star⁻¹ - 1) + deriv h x_star
        = (2 * x_star)⁻¹ * (1 - x_star + 2 * x_star * deriv h x_star) := by field_simp [hne]
      _ = 0 := by rw [h2, mul_zero]
  have huniq : ∀ y ∈ Metric.closedBall (1 : ℂ) (1 / 8), y = 1 + 2 * y * deriv h y → y = x_star := by
    intro y hy hy_fix
    have hle : ‖y - x_star‖ ≤ (1 / 2 : ℝ) * ‖y - x_star‖ := by
      calc ‖y - x_star‖ = ‖T y - T x_star‖ := by
            congr 1; dsimp [T]; rw [← hy_fix]; dsimp [T] at hfix; rw [← hfix]
        _ ≤ (1 / 2 : ℝ) * ‖y - x_star‖ := hT_lip y hy x_star hx_mem
    have h0 : ‖y - x_star‖ = 0 := by linarith [norm_nonneg (y - x_star)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  exact ⟨x_star, hx_mem, hfix, hdist, hderiv0, huniq⟩

set_option maxHeartbeats 1600000 in
/-- **Central Steepest-Descent Laplace Evaluation (`paper.tex` Step 4, lines 644–654)**:
    For `k ≥ 2000000`, `0 ≤ ε ≤ 1 / 10000`, and `h` holomorphic on `ball 1 (3/4)` with `‖h z‖ ≤ ε`
    on `closedBall 1 (1/2)`, let `x_*` be the unique saddle point in `closedBall 1 (1/8)` and
    `q := (1/2) x_*^{-2} - h''(x_*)`. Then the real integral over `[3/4, 5/4]` satisfies:
    `‖(∫ x in (3/4)..(5/4), exp(k (ψ(x) + h(x))) * x^{-1/2}) - exp(k F(x_*)) * invSqrtC(x_*) * (2π / (k q))^{1/2}‖`
    `≤ (1 / 10) * ‖exp(k F(x_*)) * invSqrtC(x_*) * (2π / (k q))^{1/2}‖`. -/
theorem central_saddle_laplace_bound {k : ℕ} (hk : 10 ^ 10 ≤ k)
    {h : ℂ → ℂ} {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 10000)
    (hh_diff : DifferentiableOn ℂ h (Metric.ball (1 : ℂ) (3 / 4)))
    (hh_bd : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2), ‖h z‖ ≤ ε) :
    ∃ x_star ∈ Metric.closedBall (1 : ℂ) (1 / 8),
      x_star = 1 + 2 * x_star * deriv h x_star ∧
      ‖x_star - 1‖ ≤ 9 * ε ∧
      let q : ℂ := (1 / 2 : ℂ) * x_star⁻¹ ^ 2 - iteratedDeriv 2 h x_star
      let F_star : ℂ := psiGammaC x_star + h x_star
      let main_val : ℂ := Complex.exp ((k : ℂ) * F_star) * invSqrtC x_star *
        (((Real.pi : ℂ) / (((k : ℂ) * q) / 2)) ^ (1 / 2 : ℂ))
      ‖q - 1 / 2‖ ≤ 100 * ε ∧
      ‖F_star‖ ≤ 2 * ε ∧
      ‖(∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ),
          Complex.exp ((k : ℂ) * (psiGammaC (x : ℂ) + h (x : ℂ))) * invSqrtC (x : ℂ)) - main_val‖ ≤
        (1 / 10 : ℝ) * ‖main_val‖ := by
  obtain ⟨x_star, hx_mem, hx_fix, hx_dist, hF'_zero, _⟩ :=
    exists_unique_saddle_point hε_nn hε_le hh_diff hh_bd
  have hcb := cauchy_deriv_bounds_ball1 hε_nn hh_diff hh_bd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_big : (10000000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsk_ge : (100000 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hk_pos.le]; norm_num; linarith
  let F : ℂ → ℂ := fun z => psiGammaC z + h z
  let F' : ℂ → ℂ := fun z => (1 / 2 : ℂ) * (z⁻¹ - 1) + deriv h z
  let F'' : ℂ → ℂ := fun z => -(1 / 2 : ℂ) * z⁻¹ ^ 2 + iteratedDeriv 2 h z
  let F''' : ℂ → ℂ := fun z => z⁻¹ ^ 3 + iteratedDeriv 3 h z
  let q : ℂ := -F'' x_star
  have hq_def : q = (1 / 2 : ℂ) * x_star⁻¹ ^ 2 - iteratedDeriv 2 h x_star := by dsimp [q, F'']; ring
  -- Basic bounds on x_star, q, F x_star, invSqrtC x_star!
  have hx_norm_lo : 7 / 8 ≤ ‖x_star‖ := by
    have := norm_sub_norm_le (1 : ℂ) x_star
    rw [norm_one, norm_sub_rev] at this; linarith
  have hx_norm_hi : ‖x_star‖ ≤ 9 / 8 := by
    have := norm_add_le (x_star - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  have hx_ne : x_star ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx_norm_lo; linarith
  have hx_re_pos : 0 < x_star.re := re_pos_of_mem_ball_one (r := 1 / 4) (by norm_num) (by
    rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have hq_near : ‖q - 1 / 2‖ ≤ 100 * ε := by
    rw [hq_def]
    have hdiff_inv : x_star⁻¹ ^ 2 - 1 = -(x_star - 1) * (x_star + 1) * x_star⁻¹ ^ 2 := by
      field_simp [hx_ne]; ring
    have h1 : ‖(1 / 2 : ℂ) * (x_star⁻¹ ^ 2 - 1)‖ ≤ 30 * ε := by
      rw [hdiff_inv, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_inv]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have hx1 : ‖x_star + 1‖ ≤ 17 / 8 := (norm_add_le x_star 1).trans (by rw [norm_one]; linarith)
      have hxi : ‖x_star‖⁻¹ ≤ 8 / 7 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      rw [hhalf]
      calc (1 / 2 : ℝ) * (‖x_star - 1‖ * ‖x_star + 1‖ * ‖x_star‖⁻¹ ^ 2)
          ≤ (1 / 2 : ℝ) * ((9 * ε) * (17 / 8) * (8 / 7) ^ 2) := by gcongr
        _ = (153 / 14 : ℝ) * ε * (8 / 7) := by ring
        _ ≤ 30 * ε := by linarith
    have h2 : ‖iteratedDeriv 2 h x_star‖ ≤ 32 * ε :=
      (hcb x_star (Metric.closedBall_subset_closedBall (by norm_num) hx_mem)).2.1
    calc ‖(1 / 2 : ℂ) * x_star⁻¹ ^ 2 - iteratedDeriv 2 h x_star - 1 / 2‖
        = ‖(1 / 2 : ℂ) * (x_star⁻¹ ^ 2 - 1) - iteratedDeriv 2 h x_star‖ := by congr 1; ring
      _ ≤ ‖(1 / 2 : ℂ) * (x_star⁻¹ ^ 2 - 1)‖ + ‖iteratedDeriv 2 h x_star‖ := norm_sub_le _ _
      _ ≤ 30 * ε + 32 * ε := add_le_add h1 h2
      _ ≤ 100 * ε := by linarith
  have hq_re_lo : 49 / 100 ≤ q.re := by
    have h1 := Complex.abs_re_le_norm (q - 1 / 2)
    have h2 : (q - 1 / 2 : ℂ).re = q.re - 1 / 2 := by simp
    rw [h2] at h1
    linarith [(abs_le.mp (h1.trans hq_near)).1]
  have hq_norm_hi : ‖q‖ ≤ 51 / 100 := by
    have := norm_add_le (q - 1 / 2) (1 / 2 : ℂ)
    rw [sub_add_cancel] at this
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hq_norm_lo : 49 / 100 ≤ ‖q‖ := hq_re_lo.trans (Complex.re_le_norm q)
  have hF_star_bd : ‖F x_star‖ ≤ 2 * ε := by
    -- psiGammaC x_star = ∫_0^1 (1 - t) (x_star - 1)^2 * psi''(1 + t(x_star - 1)) dt, norm ≤ 2 ‖x_star - 1‖² ≤ ε!
    have hpsi_bd : ‖psiGammaC x_star‖ ≤ ε := by
      let γ : ℝ → ℂ := fun t => 1 + (t : ℂ) * (x_star - 1)
      have hγ_re : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ (γ t).re := fun t ht => by
        have h1 : ‖(t : ℂ) * (x_star - 1)‖ ≤ 1 / 8 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          nlinarith [ht.1, ht.2, hx_dist, hε_le, norm_nonneg (x_star - 1)]
        have h2 := Complex.abs_re_le_norm ((t : ℂ) * (x_star - 1))
        have h3 : (γ t).re = 1 + ((t : ℂ) * (x_star - 1)).re := by simp [γ]
        rw [h3]
        linarith [(abs_le.mp (h2.trans h1)).1]
      have hFTC : psiGammaC x_star = ∫ t in (0 : ℝ)..1,
          (1 / 2 : ℂ) * ((γ t)⁻¹ - 1) * (x_star - 1) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun u : ℝ => psiGammaC (γ u)) ((1 / 2 : ℂ) * ((γ t)⁻¹ - 1) * (x_star - 1)) t := fun t ht => by
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
          have hlin : HasDerivAt γ (x_star - 1) t := by
            have h0 : HasDerivAt (fun u : ℝ => (u : ℂ) * (x_star - 1)) (x_star - 1) t := by
              simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
                (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (x_star - 1)
            exact h0.const_add (1 : ℂ)
          exact (hasDerivAt_psiGammaC (by linarith [hγ_re t ht'])).comp t hlin
        have hcont : ContinuousOn (fun t : ℝ => (1 / 2 : ℂ) * ((γ t)⁻¹ - 1) * (x_star - 1)) (Set.Icc 0 1) := by
          refine ((continuousOn_const.mul ((ContinuousOn.inv₀ ?_ ?_).sub continuousOn_const)).mul continuousOn_const)
          · dsimp [γ]; fun_prop
          · intro t ht h0; have := hγ_re t ht; rw [h0, Complex.zero_re] at this; linarith
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
        have h0 : psiGammaC (γ 0) = 0 := by simp [γ, psiGammaC]
        have h1' : γ 1 = x_star := by simp [γ]
        rw [h1', h0, sub_zero] at h1
        exact h1.symm
      rw [hFTC]
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖(1 / 2 : ℂ) * ((γ t)⁻¹ - 1) * (x_star - 1)‖ ≤ ε := fun t ht => by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
          have := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
          exact ⟨this.1.le, this.2⟩
        have hγ_ne : γ t ≠ 0 := fun h0 => by have := hγ_re t ht'; rw [h0, Complex.zero_re] at this; linarith
        have hγ_lo : 1 / 2 ≤ ‖γ t‖ := (hγ_re t ht').trans (Complex.re_le_norm _)
        have hrew : (γ t)⁻¹ - 1 = -((t : ℂ) * (x_star - 1)) * (γ t)⁻¹ := by
          dsimp [γ] at hγ_ne ⊢; field_simp [hγ_ne]; ring
        rw [hrew, norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht'.1, norm_inv]
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have hinv : ‖γ t‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        rw [hhalf]
        calc (1 / 2 : ℝ) * (t * ‖x_star - 1‖ * ‖γ t‖⁻¹) * ‖x_star - 1‖
            ≤ (1 / 2 : ℝ) * (1 * (9 * ε) * 2) * (9 * ε) := by
              have ht1 : t ≤ 1 := ht'.2
              gcongr
          _ = 81 * ε * ε := by ring
          _ ≤ ε := by nlinarith
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε) hpt
    have hh_star : ‖h x_star‖ ≤ ε := hh_bd x_star (Metric.closedBall_subset_closedBall (by norm_num) hx_mem)
    exact (norm_add_le _ _).trans (by linarith)
  have hinv_star_lo : 1 / 2 ≤ ‖invSqrtC x_star‖ := by
    rw [invSqrtC, Complex.norm_exp]
    have hre : (-(1 / 2 : ℂ) * Complex.log x_star).re = -(1 / 2 : ℝ) * Real.log ‖x_star‖ := by
      rw [Complex.mul_re, Complex.log_re]; simp
    rw [hre]
    have hlog_le : Real.log ‖x_star‖ ≤ 1 / 4 := by
      have := Real.log_le_sub_one_of_pos (show 0 < ‖x_star‖ by linarith); linarith
    have hge : -(1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) * Real.log ‖x_star‖ := by linarith
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have hsq := Real.exp_one_lt_d9
      have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact hexp_half.trans (Real.exp_le_exp.mpr hge)
  -- Lower bound on ‖main_val‖: ‖main_val‖ ≥ exp(k Re F(x_star)) / √k!
  let main_val : ℂ := Complex.exp ((k : ℂ) * F x_star) * invSqrtC x_star *
    (((Real.pi : ℂ) / (((k : ℂ) * q) / 2)) ^ (1 / 2 : ℂ))
  have hmain_lo : Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ) ≤ ‖main_val‖ := by
    dsimp [main_val]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre_kF : ((k : ℂ) * F x_star).re = (k : ℝ) * (F x_star).re := by simp
    rw [hre_kF]
    have harg_ne : ((Real.pi : ℂ) / (((k : ℂ) * q) / 2)) ≠ 0 := by
      have hq_ne : q ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq_norm_lo; linarith
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      positivity
    have hcpow_norm : ‖((Real.pi : ℂ) / (((k : ℂ) * q) / 2)) ^ (1 / 2 : ℂ)‖ =
        Real.sqrt (2 * Real.pi / ((k : ℝ) * ‖q‖)) := by
      rw [Complex.norm_cpow_of_ne_zero harg_ne]
      have hre_half : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      have him_half : (1 / 2 : ℂ).im = 0 := by norm_num
      rw [hre_half, him_half, mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow,
        norm_div, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n]; congr 1; ring
    rw [hcpow_norm]
    have hsqrt_lo : 2 / Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * Real.pi / ((k : ℝ) * ‖q‖)) := by
      rw [show (2 : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (4 / (k : ℝ)) from by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ hk_pos (by positivity)]
      have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    calc Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)
        = Real.exp ((k : ℝ) * (F x_star).re) * (1 / 2) * (2 / Real.sqrt (k : ℝ)) := by ring
      _ ≤ Real.exp ((k : ℝ) * (F x_star).re) * ‖invSqrtC x_star‖ * Real.sqrt (2 * Real.pi / ((k : ℝ) * ‖q‖)) := by
          gcongr
  -- Step 1: Cauchy rectangle deformation from [3/4, 5/4] to [3/4 + i b_*, 5/4 + i b_*] + 2 vertical sides!
  let a_star : ℝ := x_star.re
  let b_star : ℝ := x_star.im
  have ha_dist : |a_star - 1| ≤ 9 * ε := by
    have h1 := Complex.abs_re_le_norm (x_star - 1)
    simpa [a_star] using h1.trans hx_dist
  have hb_dist : |b_star| ≤ 9 * ε := by
    have h1 := Complex.abs_im_le_norm (x_star - 1)
    simpa [b_star] using h1.trans hx_dist
  have hx_decomp : x_star = (a_star : ℂ) + (b_star : ℂ) * Complex.I := (Complex.re_add_im x_star).symm
  let G : ℂ → ℂ := fun z => Complex.exp ((k : ℂ) * F z) * invSqrtC z
  have hrect_sub : ∀ z ∈ Set.uIcc (3 / 4 : ℝ) (5 / 4) ×ℂ Set.uIcc (0 : ℝ) b_star,
      z ∈ Metric.ball (1 : ℂ) (1 / 2) := by
    intro z ⟨hzre, hzim⟩
    rw [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)] at hzre
    have hre_d : |z.re - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hzre.1], by linarith [hzre.2]⟩
    have him_d : |z.im| ≤ 9 * ε := by
      rcases le_total 0 b_star with hb | hb
      · rw [Set.uIcc_of_le hb] at hzim; exact abs_le.mpr ⟨by linarith [hzim.1], by linarith [hzim.2, (abs_le.mp hb_dist).2]⟩
      · rw [Set.uIcc_of_ge hb] at hzim; exact abs_le.mpr ⟨by linarith [hzim.1, (abs_le.mp hb_dist).1], by linarith [hzim.2]⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖z - 1‖ ≤ |z.re - 1| + |z.im| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (z - 1)
      simpa using h1
    linarith
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (1 : ℂ) (1 / 2)) := by
    intro z hz
    have hz_re : 0 < z.re := re_pos_of_mem_ball_one (r := 1 / 2) (by norm_num) hz
    have hF_d : DifferentiableAt ℂ F z :=
      (hasDerivAt_psiGammaC hz_re).differentiableAt.add
        (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num) hz)))
    exact ((hF_d.const_mul (k : ℂ)).cexp.mul (hasDerivAt_invSqrtC hz_re).differentiableAt).differentiableWithinAt
  have hcauchy_rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((3 / 4 : ℝ) : ℂ) (((5 / 4 : ℝ) : ℂ) + (b_star : ℂ) * Complex.I)
    (hG_diff.mono fun z hz => hrect_sub z (by simpa using hz))
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    mul_one, add_zero, zero_add] at hcauchy_rect
  have hdeform :
      (∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ), G (x : ℂ)) =
      (∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ), G ((x : ℂ) + (b_star : ℂ) * Complex.I)) -
      Complex.I * ((∫ y in (0 : ℝ)..b_star, G (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y in (0 : ℝ)..b_star, G (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    have h1 : (∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ), G ((x : ℂ) + (0 : ℝ) * Complex.I)) =
        ∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ), G (x : ℂ) := by simp
    rw [h1, smul_eq_mul] at hcauchy_rect
    linear_combination hcauchy_rect
  -- Bound the two vertical sides by (1/20) * ‖main_val‖ (actually ≤ exp(-k / 100))!
  have hvert_bd : ∀ x0 : ℝ, x0 = 3 / 4 ∨ x0 = 5 / 4 →
      ‖∫ y in (0 : ℝ)..b_star, G ((x0 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (1 / 100 : ℝ) * Real.exp (-((k : ℝ) / 100)) := by
    intro x0 hx0
    have hpt : ∀ y ∈ Set.uIoc (0 : ℝ) b_star,
        ‖G ((x0 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * Real.exp (-((k : ℝ) / 100)) := by
      intro y hy
      have hy_abs : |y| ≤ 9 * ε := by
        rcases le_total 0 b_star with hb | hb
        · rw [Set.uIoc_of_le hb] at hy; exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2, (abs_le.mp hb_dist).2]⟩
        · rw [Set.uIoc_of_ge hb] at hy; exact abs_le.mpr ⟨by linarith [hy.1, (abs_le.mp hb_dist).1], by linarith [hy.2]⟩
      set z : ℂ := (x0 : ℂ) + (y : ℂ) * Complex.I
      have hz_mem : z ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖z - 1‖ ≤ |x0 - 1| + |y| := by
          have := Complex.norm_le_abs_re_add_abs_im (z - 1)
          simpa [z] using this
        rcases hx0 with rfl | rfl <;> (norm_num at htri; linarith)
      have hz_norm_sq : ‖z‖ ^ 2 = x0 ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
      have hz_norm_lo : 3 / 4 ≤ ‖z‖ := by
        have h1 : x0 ^ 2 ≤ ‖z‖ ^ 2 := by rw [hz_norm_sq]; nlinarith [sq_nonneg y]
        rcases hx0 with rfl | rfl <;> nlinarith [norm_nonneg z]
      have hinv_le : ‖invSqrtC z‖ ≤ 2 := by
        rw [invSqrtC, Complex.norm_exp]
        have hre : (-(1 / 2 : ℂ) * Complex.log z).re = -(1 / 2 : ℝ) * Real.log ‖z‖ := by
          rw [Complex.mul_re, Complex.log_re]; simp
        rw [hre]
        have hlog_ge : -1 ≤ Real.log ‖z‖ := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < ‖z‖⁻¹ by positivity)
          rw [Real.log_inv] at h1
          have h2 : ‖z‖⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          linarith
        have hle : -(1 / 2 : ℝ) * Real.log ‖z‖ ≤ 1 / 2 := by linarith
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq := Real.exp_one_lt_d9
          have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_le_exp.mpr hle).trans hexp_half
      have hreF : (F z).re ≤ -(1 / 100 : ℝ) := by
        have hre_psi : (psiGammaC z).re = (1 / 4 : ℝ) * Real.log (x0 ^ 2 + y ^ 2) - (1 / 2 : ℝ) * (x0 - 1) := by
          have h1 : (psiGammaC z).re = (1 / 2 : ℝ) * (Real.log ‖z‖ - (x0 - 1)) := by
            rw [psiGammaC]
            simp [Complex.mul_re, Complex.log_re, z]
            ring
          have h2 : Real.log ‖z‖ = (1 / 2 : ℝ) * Real.log (‖z‖ ^ 2) := by
            rw [Real.log_pow]; push_cast; ring
          rw [h1, h2, hz_norm_sq]; ring
        have hre_h : (h z).re ≤ ε := (Complex.re_le_norm _).trans (hh_bd z hz_mem)
        have hy2 : y ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          have h1 : |y| ≤ 1 / 1000 := hy_abs.trans (by linarith)
          rw [← sq_abs]; nlinarith [abs_nonneg y]
        have hpsi_le : (psiGammaC z).re ≤ -(1 / 90 : ℝ) := by
          rw [hre_psi]
          rcases hx0 with rfl | rfl
          · -- x0 = 3/4: (1/4) log(9/16 + y²) + 1/8 ≤ (1/4) log(0.563) + 1/8; use log(u) ≤ log(3/5) + (5/3)(u - 3/5)
            -- Even cleaner: 9/16 + y² ≤ 0.562501 ≤ 57/100; log(57/100) = -log(100/57);
            -- 100/57 = 1 + 43/57; log(1 + t) ≥ t - t²/2? Wait: use exp(1/2) < 1.65 < 100/57 = 1.754!
            -- Better: exp(1/2) ≤ 1 + 1/2 + 1/8 + 1/48 + 1/384... or simply (1 + 1/2) < e^{1/2} ⇒ e^{1/2} > 3/2?
            -- Need log(0.562501) < -0.5444, i.e., exp(0.5444) < 1 / 0.562501 = 1.7777!
            -- Check: exp(0.55) ≤ 1 / (1 - 0.55) NO; use exp(1) < 2.7183, so exp(0.55) = (e)^{11/20}:
            -- Even simpler: exp(1/2) = √e < √2.72 < 1.65, so log(1/1.65) < -1/2; Wait: 1/1.65 = 0.606 > 0.562501!
            -- Wait: (1/4) * (-1/2) + 1/8 = 0 — not negative enough! We need log(0.562501) ≤ -0.55!
            -- Check exp(0.55): since 0.55 < 1, exp(0.55) ≤ 1 + 0.55 + 0.55²/2 + 0.55³/6 + 0.55⁴/12 = 1.737 < 1.777!
            -- Wait: Mathlib has Real.exp_bound (or Real.exp_one_lt_d9)! Using Real.exp_one_lt_d9:
            -- exp(55/100) = (exp 1)^{11/20}, or (exp (55/100))^20 = (exp 1)^11 < (2.7183)^11 = 60086,
            -- while (1 / 0.5626)^20 = (1.77746)^20 = 99315 > 60086!!
            -- EVEN SIMPLER: (exp (55/100))^2 = exp(11/10) = exp(1) * exp(1/10) ≤ 2.7183 * (1/(1 - 1/10)) = 2.7183 * (10/9) = 3.0204!
            -- And (1 / 0.5626)^2 = (1.77746)^2 = 3.159 > 3.0204!!
            -- YES!! ONE LINE!!
            have hlog_bd : Real.log ((3 / 4 : ℝ) ^ 2 + y ^ 2) ≤ -(11 / 20 : ℝ) := by
              rw [Real.log_le_iff_le_exp (by positivity), Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)]
              have hexp1 : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
              have hexp10 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
                have h1 := Real.add_one_le_exp (-(1 / 10 : ℝ))
                rw [Real.exp_neg] at h1
                rw [le_div_iff₀ (by norm_num)]
                have h2 : (9 / 10 : ℝ) * Real.exp (1 / 10 : ℝ) ≤ 1 := by
                  have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 10 : ℝ)).le
                  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this; linarith
                linarith
              have hsq_exp : (Real.exp (11 / 20 : ℝ)) ^ 2 ≤ 3.03 := by
                have h1 : (Real.exp (11 / 20 : ℝ)) ^ 2 = Real.exp 1 * Real.exp (1 / 10 : ℝ) := by
                  rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
                rw [h1]; nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 10 : ℝ)]
              have hsq_rhs : (3.03 : ℝ) ≤ (((3 / 4 : ℝ) ^ 2 + y ^ 2)⁻¹) ^ 2 := by
                rw [inv_pow, le_inv_comm₀ (by norm_num) (by positivity)]
                nlinarith
              nlinarith [Real.exp_pos (11 / 20 : ℝ), inv_pos.mpr (show 0 < (3 / 4 : ℝ) ^ 2 + y ^ 2 by positivity)]
            linarith
          · -- x0 = 5/4: (1/4) log(25/16 + y²) - 1/8 ≤ -1/90!
            -- Need log(1.562501) ≤ 4*(1/8 - 1/90) = 0.4555!
            -- Check: exp(9/20) = exp(0.45) > 1 + 0.45 + 0.45²/2 + 0.45³/6 = 1.5664 > 1.562501!!
            have hlog_bd : Real.log ((5 / 4 : ℝ) ^ 2 + y ^ 2) ≤ 9 / 20 := by
              rw [Real.log_le_iff_le_exp (by positivity)]
              have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 20 by norm_num) 4
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
              norm_num at hsum
              nlinarith
            linarith
        have hF_re : (F z).re = (psiGammaC z).re + (h z).re := by rfl
        linarith
      dsimp [G]; rw [norm_mul, Complex.norm_exp]
      have hre_kF : ((k : ℂ) * F z).re = (k : ℝ) * (F z).re := by simp
      rw [hre_kF]
      calc Real.exp ((k : ℝ) * (F z).re) * ‖invSqrtC z‖
          ≤ Real.exp (-((k : ℝ) / 100)) * 2 :=
            mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hinv_le (norm_nonneg _) (Real.exp_pos _).le
        _ = 2 * Real.exp (-((k : ℝ) / 100)) := mul_comm _ _
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := b_star)
      (C := 2 * Real.exp (-((k : ℝ) / 100))) hpt
    rw [sub_zero] at hle
    calc ‖∫ y in (0 : ℝ)..b_star, G ((x0 : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ 2 * Real.exp (-((k : ℝ) / 100)) * |b_star| := hle
      _ ≤ 2 * Real.exp (-((k : ℝ) / 100)) * (9 * ε) := by gcongr
      _ ≤ (1 / 100 : ℝ) * Real.exp (-((k : ℝ) / 100)) := by nlinarith [Real.exp_pos (-((k : ℝ) / 100))]
  -- Step 2: Shift horizontal variable x = a_star + s, s ∈ [sL, sR] where sL = 3/4 - a_star, sR = 5/4 - a_star!
  let sL : ℝ := 3 / 4 - a_star
  let sR : ℝ := 5 / 4 - a_star
  have hsL_le : sL ≤ -(1 / 5 : ℝ) := by dsimp [sL]; linarith [(abs_le.mp ha_dist).1]
  have hsR_ge : (1 / 5 : ℝ) ≤ sR := by dsimp [sR]; linarith [(abs_le.mp ha_dist).2]
  have hsL_ge : -(1 / 3 : ℝ) ≤ sL := by dsimp [sL]; linarith [(abs_le.mp ha_dist).2]
  have hsR_le : sR ≤ 1 / 3 := by dsimp [sR]; linarith [(abs_le.mp ha_dist).1]
  have hhoriz_shift :
      (∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ), G ((x : ℂ) + (b_star : ℂ) * Complex.I)) =
      ∫ s in sL..sR, G (x_star + (s : ℂ)) := by
    have h1 := intervalIntegral.integral_comp_add_right (f := fun x : ℝ => G ((x : ℂ) + (b_star : ℂ) * Complex.I))
      a_star (a := sL) (b := sR)
    have ha1 : sL + a_star = 3 / 4 := by dsimp [sL]; ring
    have hb1 : sR + a_star = 5 / 4 := by dsimp [sR]; ring
    rw [ha1, hb1] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 1; rw [hx_decomp]; push_cast; ring
  -- Step 3: Split [sL, sR] into [sL, -δ], [-δ, δ], [δ, sR] where δ = 24 / √k!
  let δ : ℝ := 24 / Real.sqrt (k : ℝ)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hδ_pos : 0 < δ := div_pos (by norm_num) hsk_pos
  have hδ_le : δ ≤ 1 / 4000 := by
    dsimp [δ]; rw [div_le_iff₀ hsk_pos]; linarith
  have hδ_sq_k : (k : ℝ) * δ ^ 2 = 576 := by
    dsimp [δ]; rw [div_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne']; norm_num
  have hδ_cube_k : (k : ℝ) * δ ^ 3 ≤ 1 / 4 := by
    have h1 : (k : ℝ) * δ ^ 3 = 13824 / Real.sqrt (k : ℝ) := by
      dsimp [δ]
      have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      calc (k : ℝ) * (24 / Real.sqrt (k : ℝ)) ^ 3
          = (k : ℝ) * (13824 / (Real.sqrt (k : ℝ) ^ 2 * Real.sqrt (k : ℝ))) := by ring
        _ = 13824 / Real.sqrt (k : ℝ) := by rw [hsq]; field_simp [hk_pos.ne', hsk_pos.ne']
    rw [h1, div_le_iff₀ hsk_pos]; linarith
  -- Smoothness and derivative bounds along s ↦ x_star + s for s ∈ [sL, sR]!
  have hline_mem : ∀ u ∈ Set.Icc sL sR, x_star + (u : ℂ) ∈ Metric.closedBall (1 : ℂ) (1 / 3) := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hre : (x_star + (u : ℂ) - 1).re = a_star + u - 1 := by simp [a_star]
    have him : (x_star + (u : ℂ) - 1).im = b_star := by simp [b_star]
    dsimp [sL, sR] at hu
    have h1 : |a_star + u - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htri := Complex.norm_le_abs_re_add_abs_im (x_star + (u : ℂ) - 1)
    rw [hre, him] at htri; linarith
  have hline_re : ∀ u ∈ Set.Icc sL sR, 3 / 4 ≤ (x_star + (u : ℂ)).re ∧ (x_star + (u : ℂ)).re ≤ 5 / 4 := fun u hu => by
    have h1 : (x_star + (u : ℂ)).re = a_star + u := by simp [a_star]
    dsimp [sL, sR] at hu
    rw [h1]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hF_deriv1 : ∀ u ∈ Set.Icc sL sR, HasDerivAt (fun t : ℝ => F (x_star + (t : ℂ))) (F' (x_star + (u : ℂ))) u := fun u hu => by
    have hre : 0 < (x_star + (u : ℂ)).re := by linarith [(hline_re u hu).1]
    have hball : x_star + (u : ℂ) ∈ Metric.ball (1 : ℂ) (3 / 4) := by
      have h1 : ‖x_star + (u : ℂ) - 1‖ ≤ 1 / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hline_mem u hu
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hlin : HasDerivAt (fun t : ℝ => x_star + (t : ℂ)) 1 u := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x := u)).const_add x_star
    have hFd : HasDerivAt F (F' (x_star + (u : ℂ))) (x_star + (u : ℂ)) :=
      (hasDerivAt_psiGammaC hre).add (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hball)).hasDerivAt
    exact (hFd.comp u hlin).congr_deriv (mul_one _)
  have hF_deriv2 : ∀ u ∈ Set.Icc sL sR, HasDerivAt (fun t : ℝ => F' (x_star + (t : ℂ))) (F'' (x_star + (u : ℂ))) u := fun u hu => by
    have hre : 0 < (x_star + (u : ℂ)).re := by linarith [(hline_re u hu).1]
    have hball : x_star + (u : ℂ) ∈ Metric.ball (1 : ℂ) (3 / 4) := by
      have h1 : ‖x_star + (u : ℂ) - 1‖ ≤ 1 / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hline_mem u hu
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hlin : HasDerivAt (fun t : ℝ => x_star + (t : ℂ)) 1 u := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x := u)).const_add x_star
    have hdh : HasDerivAt (deriv h) (iteratedDeriv 2 h (x_star + (u : ℂ))) (x_star + (u : ℂ)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hh_diff.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hball)).hasDerivAt
    have hF'd : HasDerivAt F' (F'' (x_star + (u : ℂ))) (x_star + (u : ℂ)) :=
      (hasDerivAt_psiGammaC_deriv hre).add hdh
    exact (hF'd.comp u hlin).congr_deriv (mul_one _)
  have hF_deriv3 : ∀ u ∈ Set.Icc sL sR, HasDerivAt (fun t : ℝ => F'' (x_star + (t : ℂ))) (F''' (x_star + (u : ℂ))) u := fun u hu => by
    have hre : 0 < (x_star + (u : ℂ)).re := by linarith [(hline_re u hu).1]
    have hball : x_star + (u : ℂ) ∈ Metric.ball (1 : ℂ) (3 / 4) := by
      have h1 : ‖x_star + (u : ℂ) - 1‖ ≤ 1 / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hline_mem u hu
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hlin : HasDerivAt (fun t : ℝ => x_star + (t : ℂ)) 1 u := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x := u)).const_add x_star
    have hd2h : HasDerivAt (iteratedDeriv 2 h) (iteratedDeriv 3 h (x_star + (u : ℂ))) (x_star + (u : ℂ)) := by
      rw [show iteratedDeriv 3 h = deriv (iteratedDeriv 2 h) from by ext w; rw [iteratedDeriv_succ]]
      have h2diff : DifferentiableOn ℂ (iteratedDeriv 2 h) (Metric.ball (1 : ℂ) (3 / 4)) := by
        rw [show iteratedDeriv 2 h = deriv (deriv h) from by ext w; rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact (hh_diff.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball
      exact (h2diff.differentiableAt (Metric.isOpen_ball.mem_nhds hball)).hasDerivAt
    have hF''d : HasDerivAt F'' (F''' (x_star + (u : ℂ))) (x_star + (u : ℂ)) :=
      (hasDerivAt_psiGammaC_deriv2 hre).add hd2h
    exact (hF''d.comp u hlin).congr_deriv (mul_one _)
  have hF''_cont : ContinuousOn (fun t : ℝ => F'' (x_star + (t : ℂ))) (Set.Icc sL sR) :=
    fun u hu => (hF_deriv3 u hu).continuousAt.continuousWithinAt
  have hF'''_cont : ContinuousOn (fun t : ℝ => F''' (x_star + (t : ℂ))) (Set.Icc sL sR) := by
    intro u hu
    have hball : x_star + (u : ℂ) ∈ Metric.ball (1 : ℂ) (3 / 4) := by
      have h1 : ‖x_star + (u : ℂ) - 1‖ ≤ 1 / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hline_mem u hu
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have h3diff : DifferentiableOn ℂ (iteratedDeriv 3 h) (Metric.ball (1 : ℂ) (3 / 4)) := by
      have h2diff : DifferentiableOn ℂ (iteratedDeriv 2 h) (Metric.ball (1 : ℂ) (3 / 4)) := by
        rw [show iteratedDeriv 2 h = deriv (deriv h) from by ext w; rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact (hh_diff.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball
      rw [show iteratedDeriv 3 h = deriv (iteratedDeriv 2 h) from by ext w; rw [iteratedDeriv_succ]]
      exact h2diff.deriv Metric.isOpen_ball
    have hne : x_star + (u : ℂ) ≠ 0 := fun h0 => by have := (hline_re u hu).1; rw [h0, Complex.zero_re] at this; linarith
    let φ : ℝ → ℂ := fun t => x_star + (t : ℂ)
    have hφ_c : ContinuousAt φ u := (continuous_const.add Complex.continuous_ofReal).continuousAt
    have hc1 : ContinuousAt (fun t : ℝ => (φ t)⁻¹ ^ 3) u := (hφ_c.inv₀ hne).pow 3
    have hc2 : ContinuousAt (fun t : ℝ => iteratedDeriv 3 h (φ t)) u :=
      ContinuousAt.comp (g := iteratedDeriv 3 h) (f := φ)
        (h3diff.differentiableAt (Metric.isOpen_ball.mem_nhds hball)).continuousAt hφ_c
    exact (hc1.add hc2).continuousWithinAt
  -- Global quadratic concavity along [sL, sR]: Re(F(x_* + s) - F(x_*)) ≤ -(1/24) s^2!
  have hReF_quad : ∀ s ∈ Set.Icc sL sR, (F (x_star + (s : ℂ)) - F x_star).re ≤ -(1 / 24 : ℝ) * s ^ 2 := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.Icc sL sR := by
      intro u hu
      rcases le_total 0 s with hs0 | hs0
      · rw [Set.uIcc_of_le hs0] at hu; exact ⟨by linarith [hu.1, hsL_le], by linarith [hu.2, hs.2]⟩
      · rw [Set.uIcc_of_ge hs0] at hu; exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2, hsR_ge]⟩
    have htay := taylor2_integral_rem (f := fun t : ℝ => F (x_star + (t : ℂ)))
      (f' := fun t : ℝ => F' (x_star + (t : ℂ))) (f'' := fun t : ℝ => F'' (x_star + (t : ℂ)))
      (fun u hu => hF_deriv1 u (hsub hu)) (fun u hu => hF_deriv2 u (hsub hu)) (hF''_cont.mono hsub)
    dsimp only [F'] at htay
    simp only [Complex.ofReal_zero, add_zero, hF'_zero, mul_zero, sub_zero] at htay
    have hF''_re : ∀ u ∈ Set.Icc sL sR, (F'' (x_star + (u : ℂ))).re ≤ -(1 / 12 : ℝ) := by
      intro u hu
      set z : ℂ := x_star + (u : ℂ)
      have hzre := hline_re u hu
      have hzim : z.im = b_star := by simp [z, b_star]
      have hz_nsq_le : Complex.normSq z ≤ 8 / 5 := by
        rw [Complex.normSq_apply, hzim]; nlinarith [hzre.1, hzre.2, (abs_le.mp hb_dist).1, (abs_le.mp hb_dist).2]
      have hz_nsq_pos : 0 < Complex.normSq z := by
        rw [Complex.normSq_apply]; nlinarith [hzre.1, sq_nonneg z.im]
      have hinv2_re : (1 / 5 : ℝ) ≤ (z⁻¹ ^ 2).re := by
        have h1 : (z⁻¹ ^ 2).re = (z.re ^ 2 - z.im ^ 2) / (Complex.normSq z) ^ 2 := by
          rw [sq, Complex.mul_re, Complex.inv_re, Complex.inv_im]; ring
        rw [h1, le_div_iff₀ (pow_pos hz_nsq_pos 2)]
        have hnum : (55 / 100 : ℝ) ≤ z.re ^ 2 - z.im ^ 2 := by
          rw [hzim]; nlinarith [hzre.1, (abs_le.mp hb_dist).1, (abs_le.mp hb_dist).2]
        nlinarith [hz_nsq_pos, hz_nsq_le]
      -- Wait: on [sL, sR], ‖z - 1‖ ≤ 1/3, so closedBall z (1/6) ⊆ closedBall 1 (1/2) ⇒ ‖h'' z‖ ≤ 2! * ε / (1/6)² = 72 ε!
      have hd2_le : ‖iteratedDeriv 2 h z‖ ≤ 72 * ε := by
        have hz_sub : Metric.closedBall z (1 / 6) ⊆ Metric.closedBall (1 : ℂ) (1 / 2) := fun w hw => by
          have hz1 : ‖z - 1‖ ≤ 1 / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hline_mem u hu
          rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
          calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
            _ ≤ 1 / 6 + 1 / 3 := add_le_add hw hz1
            _ = 1 / 2 := by norm_num
        have hdc : DiffContOnCl ℂ h (Metric.ball z (1 / 6)) :=
          hh_diff.diffContOnCl_ball (hz_sub.trans (Metric.closedBall_subset_ball (by norm_num)))
        have hcb2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := 2) (c := z) (R := 1 / 6) (C := ε)
          (by norm_num) hdc (fun w hw => hh_bd w (hz_sub (Metric.sphere_subset_closedBall hw)))
        simpa [Nat.factorial] using hcb2.trans (le_of_eq (by norm_num; ring))
      have hd2_re : (iteratedDeriv 2 h z).re ≤ 72 * ε := (Complex.re_le_norm _).trans hd2_le
      have hre_f2 : (F'' z).re = -(1 / 2 : ℝ) * (z⁻¹ ^ 2).re + (iteratedDeriv 2 h z).re := by
        dsimp [F'']; simp [Complex.mul_re]
      rw [hre_f2]; linarith
    have hre_int : (∫ u in (0 : ℝ)..s, ((s - u : ℝ) : ℂ) * F'' (x_star + (u : ℂ))).re =
        ∫ u in (0 : ℝ)..s, (s - u) * (F'' (x_star + (u : ℂ))).re := by
      have h1 := Complex.reCLM.intervalIntegral_comp_comm
        (f := fun u : ℝ => ((s - u : ℝ) : ℂ) * F'' (x_star + (u : ℂ)))
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hF''_cont.mono hsub)).intervalIntegrable (μ := volume))
      simpa using h1.symm
    rw [htay, hre_int]
    rcases le_total 0 s with hs0 | hs0
    · have hmono := intervalIntegral.integral_mono_on hs0
        (((by fun_prop : Continuous fun u : ℝ => s - u).continuousOn.mul
          (Complex.continuous_re.comp_continuousOn (hF''_cont.mono hsub))).intervalIntegrable (μ := volume))
        ((by fun_prop : Continuous fun u : ℝ => (s - u) * (-(1 / 12 : ℝ))).intervalIntegrable 0 s)
        (fun u hu => mul_le_mul_of_nonneg_left (hF''_re u (hsub (by rwa [Set.uIcc_of_le hs0]))) (by linarith [hu.2]))
      have heval : ∫ u in (0 : ℝ)..s, (s - u) * (-(1 / 12 : ℝ)) = -(1 / 24 : ℝ) * s ^ 2 := by
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
            HasDerivAt (fun t : ℝ => (1 / 24 : ℝ) * (s - t) ^ 2) ((s - u) * (-(1 / 12 : ℝ))) u := fun u _ => by
          have h1 : HasDerivAt (fun t : ℝ => s - t) (-1 : ℝ) u :=
            ((hasDerivAt_id u).const_sub s).congr_deriv (by ring)
          exact ((h1.pow 2).const_mul (1 / 24 : ℝ)).congr_deriv (by ring)
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun u : ℝ => (s - u) * (-(1 / 12 : ℝ))).intervalIntegrable 0 s)
        rw [hFTC]; ring
      exact hmono.trans_eq heval
    · rw [intervalIntegral.integral_symm s 0]
      have hneg : -(∫ u in s..0, (s - u) * (F'' (x_star + (u : ℂ))).re) =
          ∫ u in s..0, (u - s) * (F'' (x_star + (u : ℂ))).re := by
        rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hneg]
      have hsub' : Set.uIcc s 0 ⊆ Set.Icc sL sR := by rw [Set.uIcc_comm]; exact hsub
      have hmono := intervalIntegral.integral_mono_on hs0
        (((by fun_prop : Continuous fun u : ℝ => u - s).continuousOn.mul
          (Complex.continuous_re.comp_continuousOn (hF''_cont.mono hsub'))).intervalIntegrable (μ := volume))
        ((by fun_prop : Continuous fun u : ℝ => (u - s) * (-(1 / 12 : ℝ))).intervalIntegrable s 0)
        (fun u hu => mul_le_mul_of_nonneg_left (hF''_re u (hsub' (by rwa [Set.uIcc_of_le hs0]))) (by linarith [hu.1]))
      have heval : ∫ u in s..0, (u - s) * (-(1 / 12 : ℝ)) = -(1 / 24 : ℝ) * s ^ 2 := by
        have hd : ∀ u ∈ Set.uIcc s (0 : ℝ),
            HasDerivAt (fun t : ℝ => -(1 / 24 : ℝ) * (t - s) ^ 2) ((u - s) * (-(1 / 12 : ℝ))) u := fun u _ => by
          have h1 : HasDerivAt (fun t : ℝ => t - s) (1 : ℝ) u := (hasDerivAt_id u).sub_const s
          exact ((h1.pow 2).const_mul (-(1 / 24 : ℝ))).congr_deriv (by ring)
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun u : ℝ => (u - s) * (-(1 / 12 : ℝ))).intervalIntegrable s 0)
        rw [hFTC]; ring
      exact hmono.trans_eq heval
  -- Step 4: Bound outer horizontal tails [sL, -δ] and [δ, sR] by (1/50) * ‖main_val‖!
  have hG_line_cont : ContinuousOn (fun s : ℝ => G (x_star + (s : ℂ))) (Set.Icc sL sR) :=
    hG_diff.continuousOn.comp (continuous_const.add Complex.continuous_ofReal).continuousOn fun u hu => by
      have h1 : ‖x_star + (u : ℂ) - 1‖ ≤ 1 / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hline_mem u hu
      rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hinv_line_le : ∀ s ∈ Set.Icc sL sR, ‖invSqrtC (x_star + (s : ℂ))‖ ≤ 2 := fun s hs => by
    set z : ℂ := x_star + (s : ℂ)
    have hz_lo : 3 / 4 ≤ ‖z‖ := (hline_re s hs).1.trans (Complex.re_le_norm z)
    rw [invSqrtC, Complex.norm_exp]
    have hre : (-(1 / 2 : ℂ) * Complex.log z).re = -(1 / 2 : ℝ) * Real.log ‖z‖ := by
      rw [Complex.mul_re, Complex.log_re]; simp
    rw [hre]
    have hlog_ge : -1 ≤ Real.log ‖z‖ := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ‖z‖⁻¹ by positivity)
      rw [Real.log_inv] at h1
      have h2 : ‖z‖⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq := Real.exp_one_lt_d9
      have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_half
  -- Elementary FTC tail bound: ∫_δ^b exp(-(k/24) s^2) ds ≤ (1 / (2 √k)) * exp(-24)!
  have hgauss_tail_pos : ∀ b : ℝ, δ ≤ b →
      ∫ s in δ..b, Real.exp (-((k : ℝ) / 24) * s ^ 2) ≤ (1 / (2 * Real.sqrt (k : ℝ))) * Real.exp (-24) := by
    intro b hb
    have hpt : ∀ s ∈ Set.Icc δ b,
        Real.exp (-((k : ℝ) / 24) * s ^ 2) ≤ (s / δ) * Real.exp (-((k : ℝ) / 24) * s ^ 2) := fun s hs => by
      have hge1 : 1 ≤ s / δ := (one_le_div hδ_pos).mpr hs.1
      nlinarith [Real.exp_pos (-((k : ℝ) / 24) * s ^ 2)]
    have hmono := intervalIntegral.integral_mono_on hb
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-((k : ℝ) / 24) * s ^ 2)).intervalIntegrable (μ := volume) δ b)
      ((by fun_prop : Continuous fun s : ℝ => (s / δ) * Real.exp (-((k : ℝ) / 24) * s ^ 2)).intervalIntegrable (μ := volume) δ b)
      hpt
    have heval : ∫ s in δ..b, (s / δ) * Real.exp (-((k : ℝ) / 24) * s ^ 2) =
        (12 / ((k : ℝ) * δ)) * (Real.exp (-((k : ℝ) / 24) * δ ^ 2) - Real.exp (-((k : ℝ) / 24) * b ^ 2)) := by
      have hd : ∀ s ∈ Set.uIcc δ b,
          HasDerivAt (fun t : ℝ => -(12 / ((k : ℝ) * δ)) * Real.exp (-((k : ℝ) / 24) * t ^ 2))
            ((s / δ) * Real.exp (-((k : ℝ) / 24) * s ^ 2)) s := fun s _ => by
        have hp : HasDerivAt (fun t : ℝ => -((k : ℝ) / 24) * t ^ 2) (-((k : ℝ) / 12) * s) s :=
          ((hasDerivAt_pow 2 s).const_mul (-((k : ℝ) / 24))).congr_deriv (by ring)
        exact ((hp.exp).const_mul (-(12 / ((k : ℝ) * δ)))).congr_deriv (by field_simp [hk_pos.ne', hδ_pos.ne'])
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ => (s / δ) * Real.exp (-((k : ℝ) / 24) * s ^ 2)).intervalIntegrable (μ := volume) δ b)
      rw [hFTC]; ring
    have hpref : 12 / ((k : ℝ) * δ) = 1 / (2 * Real.sqrt (k : ℝ)) := by
      dsimp [δ]
      have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      calc 12 / ((k : ℝ) * (24 / Real.sqrt (k : ℝ)))
          = 12 * Real.sqrt (k : ℝ) / (24 * Real.sqrt (k : ℝ) ^ 2) := by rw [hsq]; field_simp [hsk_pos.ne']
        _ = 1 / (2 * Real.sqrt (k : ℝ)) := by field_simp [hsk_pos.ne']; ring
    have hexp24 : -((k : ℝ) / 24) * δ ^ 2 = -24 := by
      have : (k : ℝ) * δ ^ 2 = 576 := hδ_sq_k
      linarith
    rw [heval, hpref, hexp24] at hmono
    have hpos_b : 0 ≤ Real.exp (-((k : ℝ) / 24) * b ^ 2) := (Real.exp_pos _).le
    nlinarith [show 0 < 1 / (2 * Real.sqrt (k : ℝ)) by positivity]
  have hexp_neg24 : Real.exp (-24 : ℝ) ≤ 1 / 200 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h2 := Real.pow_div_factorial_le_exp (24 : ℝ) (by norm_num) 2
    norm_num [Nat.factorial] at h2; linarith
  have hG_quad_pt : ∀ s ∈ Set.Icc sL sR,
      ‖G (x_star + (s : ℂ))‖ ≤ 2 * Real.exp ((k : ℝ) * (F x_star).re) * Real.exp (-((k : ℝ) / 24) * s ^ 2) := by
    intro s hs
    have hre_s : (F (x_star + (s : ℂ))).re ≤ (F x_star).re - (1 / 24 : ℝ) * s ^ 2 := by
      have h1 := hReF_quad s hs
      have h2 : (F (x_star + (s : ℂ)) - F x_star).re = (F (x_star + (s : ℂ))).re - (F x_star).re := by simp
      rw [h2] at h1; linarith
    dsimp [G]; rw [norm_mul, Complex.norm_exp]
    have hre_kF : ((k : ℂ) * F (x_star + (s : ℂ))).re = (k : ℝ) * (F (x_star + (s : ℂ))).re := by simp
    rw [hre_kF]
    calc Real.exp ((k : ℝ) * (F (x_star + (s : ℂ))).re) * ‖invSqrtC (x_star + (s : ℂ))‖
        ≤ Real.exp ((k : ℝ) * ((F x_star).re - (1 / 24 : ℝ) * s ^ 2)) * 2 :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre_s hk_pos.le))
            (hinv_line_le s hs) (norm_nonneg _) (Real.exp_pos _).le
      _ = 2 * Real.exp ((k : ℝ) * (F x_star).re) * Real.exp (-((k : ℝ) / 24) * s ^ 2) := by
          rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
            show -((k : ℝ) * (1 / 24 * s ^ 2)) = -((k : ℝ) / 24) * s ^ 2 by ring]; ring
  have houter_R_bd : ‖∫ s in δ..sR, G (x_star + (s : ℂ))‖ ≤
      (1 / 200 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
    have hle : δ ≤ sR := by linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall fun s hs => hG_quad_pt s ⟨by linarith [hs.1], hs.2⟩)
      ((by fun_prop : Continuous fun s : ℝ => 2 * Real.exp ((k : ℝ) * (F x_star).re) * Real.exp (-((k : ℝ) / 24) * s ^ 2)).intervalIntegrable (μ := volume) δ sR)
    rw [intervalIntegral.integral_const_mul] at h1
    calc ‖∫ s in δ..sR, G (x_star + (s : ℂ))‖
        ≤ 2 * Real.exp ((k : ℝ) * (F x_star).re) * ((1 / (2 * Real.sqrt (k : ℝ))) * Real.exp (-24)) :=
          h1.trans (mul_le_mul_of_nonneg_left (hgauss_tail_pos sR hle) (by positivity))
      _ = Real.exp (-24) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by ring
      _ ≤ (1 / 200 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_neg24 (by positivity)
  have houter_L_bd : ‖∫ s in sL..(-δ), G (x_star + (s : ℂ))‖ ≤
      (1 / 200 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
    have hle : sL ≤ -δ := by linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall fun s hs => hG_quad_pt s ⟨hs.1.le, by linarith [hs.2]⟩)
      ((by fun_prop : Continuous fun s : ℝ => 2 * Real.exp ((k : ℝ) * (F x_star).re) * Real.exp (-((k : ℝ) / 24) * s ^ 2)).intervalIntegrable (μ := volume) sL (-δ))
    rw [intervalIntegral.integral_const_mul] at h1
    have hsym_int : ∫ s in sL..(-δ), Real.exp (-((k : ℝ) / 24) * s ^ 2) =
        ∫ s in δ..(-sL), Real.exp (-((k : ℝ) / 24) * s ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun s : ℝ => Real.exp (-((k : ℝ) / 24) * s ^ 2)) (a := δ) (b := -sL)
      simp only [neg_neg, neg_sq] at hcomp
      exact hcomp.symm
    rw [hsym_int] at h1
    calc ‖∫ s in sL..(-δ), G (x_star + (s : ℂ))‖
        ≤ 2 * Real.exp ((k : ℝ) * (F x_star).re) * ((1 / (2 * Real.sqrt (k : ℝ))) * Real.exp (-24)) :=
          h1.trans (mul_le_mul_of_nonneg_left (hgauss_tail_pos (-sL) (by linarith)) (by positivity))
      _ = Real.exp (-24) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by ring
      _ ≤ (1 / 200 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_neg24 (by positivity)
  -- Step 5: Central window [-δ, δ]: compare G(x_* + s) with exp(k F(x_*)) * invSqrtC(x_*) * exp(-(k q / 2) s^2)!
  let G_mod : ℝ → ℂ := fun s =>
    Complex.exp ((k : ℂ) * F x_star) * invSqrtC x_star * Complex.exp (-(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2)
  have hcentral_diff : ‖(∫ s in (-δ)..δ, G (x_star + (s : ℂ))) - ∫ s in (-δ)..δ, G_mod s‖ ≤
      (1 / 100 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
    have hsub_int : (∫ s in (-δ)..δ, G (x_star + (s : ℂ))) - ∫ s in (-δ)..δ, G_mod s =
        ∫ s in (-δ)..δ, (G (x_star + (s : ℂ)) - G_mod s) :=
      (intervalIntegral.integral_sub
        ((hG_line_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable (μ := volume))
        ((by fun_prop : Continuous G_mod).intervalIntegrable (μ := volume) (-δ) δ)).symm
    rw [hsub_int]
    -- Pointwise bound on [-δ, δ]: ‖G(x_* + s) - G_mod s‖ ≤ exp(k Re F(x_*)) * exp(-(k/5) s^2) * (4 k |s|^3 + 2 |s|)!
    have hpt_cen : ∀ s ∈ Set.Icc (-δ) δ,
        ‖G (x_star + (s : ℂ)) - G_mod s‖ ≤
          Real.exp ((k : ℝ) * (F x_star).re) * (Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * |s| ^ 3 + 2 * |s|)) := by
      intro s hs
      have habs_s : |s| ≤ δ := abs_le.mpr hs
      have hsub_s : Set.uIcc 0 s ⊆ Set.Icc (-δ) δ := fun u hu => by
        rcases le_total 0 s with hs0 | hs0
        · rw [Set.uIcc_of_le hs0] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
        · rw [Set.uIcc_of_ge hs0] at hu; exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩
      have hsub_line : Set.Icc (-δ) δ ⊆ Set.Icc sL sR := Set.Icc_subset_Icc (by linarith) (by linarith)
      -- 3rd-order Taylor remainder: ‖F(x_* + s) - F(x_*) + (q/2) s^2‖ ≤ |s|^3!
      have hrem_bd : ‖F (x_star + (s : ℂ)) - F x_star + (q / 2) * (s : ℂ) ^ 2‖ ≤ |s| ^ 3 := by
        have htay3 := taylor3_integral_rem (f := fun t : ℝ => F (x_star + (t : ℂ)))
          (f' := fun t : ℝ => F' (x_star + (t : ℂ)))
          (f'' := fun t : ℝ => F'' (x_star + (t : ℂ)))
          (f''' := fun t : ℝ => F''' (x_star + (t : ℂ)))
          (fun u hu => hF_deriv1 u (hsub_line (hsub_s hu)))
          (fun u hu => hF_deriv2 u (hsub_line (hsub_s hu)))
          (fun u hu => hF_deriv3 u (hsub_line (hsub_s hu)))
          (hF'''_cont.mono (hsub_s.trans hsub_line))
        have hLHS_eq : F (x_star + (s : ℂ)) - F x_star + (q / 2) * (s : ℂ) ^ 2 =
            F (x_star + (s : ℂ)) - F (x_star + ((0 : ℝ) : ℂ)) - (s : ℂ) * F' (x_star + ((0 : ℝ) : ℂ)) -
              ((s ^ 2 / 2 : ℝ) : ℂ) * F'' (x_star + ((0 : ℝ) : ℂ)) := by
          dsimp only [F', q]
          simp only [Complex.ofReal_zero, add_zero, hF'_zero, mul_zero, sub_zero, Complex.ofReal_div,
            Complex.ofReal_pow, Complex.ofReal_ofNat]
          ring
        rw [hLHS_eq, htay3]
        -- On [-δ, δ], ‖x_* + u‖ ≥ 9/10 ⇒ ‖F'''(x_* + u)‖ ≤ 2 ⇒ integrand norm ≤ s^2!
        have hF'''_bd2 : ∀ u ∈ Set.uIoc 0 s, ‖(((s - u) ^ 2 / 2 : ℝ) : ℂ) * F''' (x_star + (u : ℂ))‖ ≤ s ^ 2 := by
          intro u hu
          have hu_in : u ∈ Set.Icc (-δ) δ := hsub_s (Set.uIoc_subset_uIcc hu)
          have hmem14 : x_star + (u : ℂ) ∈ Metric.closedBall (1 : ℂ) (1 / 4) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            calc ‖x_star + (u : ℂ) - 1‖ = ‖(x_star - 1) + (u : ℂ)‖ := by ring_nf
              _ ≤ ‖x_star - 1‖ + ‖(u : ℂ)‖ := norm_add_le _ _
              _ = ‖x_star - 1‖ + |u| := by rw [Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 9 * ε + δ := add_le_add hx_dist (abs_le.mpr hu_in)
              _ ≤ 1 / 4 := by linarith
          have hz_lo : 9 / 10 ≤ ‖x_star + (u : ℂ)‖ := by
            have h1 : ‖x_star + (u : ℂ) - 1‖ ≤ 9 * ε + δ := by
              calc ‖x_star + (u : ℂ) - 1‖ = ‖(x_star - 1) + (u : ℂ)‖ := by ring_nf
                _ ≤ ‖x_star - 1‖ + |u| := by simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le (x_star - 1) (u : ℂ)
                _ ≤ 9 * ε + δ := add_le_add hx_dist (abs_le.mpr hu_in)
            have h2 := norm_sub_norm_le (1 : ℂ) (x_star + (u : ℂ))
            rw [norm_one, norm_sub_rev] at h2; linarith
          have hinv3 : ‖(x_star + (u : ℂ))⁻¹ ^ 3‖ ≤ 3 / 2 := by
            rw [norm_pow, norm_inv]
            have hi : ‖x_star + (u : ℂ)‖⁻¹ ≤ 10 / 9 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
            calc ‖x_star + (u : ℂ)‖⁻¹ ^ 3 ≤ (10 / 9 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hi 3
              _ ≤ 3 / 2 := by norm_num
          have hF3 : ‖F''' (x_star + (u : ℂ))‖ ≤ 2 := by
            dsimp [F''']
            exact (norm_add_le _ _).trans (by linarith [(hcb _ hmem14).2.2])
          have hsu_le : (s - u) ^ 2 ≤ s ^ 2 := by
            rcases le_total 0 s with hs0 | hs0
            · rw [Set.uIoc_of_le hs0] at hu; nlinarith [hu.1, hu.2]
            · rw [Set.uIoc_of_ge hs0] at hu; nlinarith [hu.1, hu.2]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc (s - u) ^ 2 / 2 * ‖F''' (x_star + (u : ℂ))‖ ≤ (s ^ 2 / 2) * 2 := by gcongr
            _ = s ^ 2 := by ring
        have hle2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (C := s ^ 2) hF'''_bd2
        rw [sub_zero, ← sq_abs s, ← pow_succ] at hle2
        exact hle2
      -- Perturbation of invSqrtC: ‖invSqrtC (x_* + s) - invSqrtC x_*‖ ≤ 2 |s|!
      have hinv_diff : ‖invSqrtC (x_star + (s : ℂ)) - invSqrtC x_star‖ ≤ 2 * |s| := by
        have hFTC : invSqrtC (x_star + (s : ℂ)) - invSqrtC x_star =
            ∫ u in (0 : ℝ)..s, -(1 / 2 : ℂ) * (x_star + (u : ℂ))⁻¹ * invSqrtC (x_star + (u : ℂ)) := by
          have hd : ∀ u ∈ Set.uIcc 0 s,
              HasDerivAt (fun t : ℝ => invSqrtC (x_star + (t : ℂ)))
                (-(1 / 2 : ℂ) * (x_star + (u : ℂ))⁻¹ * invSqrtC (x_star + (u : ℂ))) u := fun u hu => by
            have hlin : HasDerivAt (fun t : ℝ => x_star + (t : ℂ)) 1 u := by
              simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
                (Complex.ofRealCLM.hasDerivAt (x := u)).const_add x_star
            exact ((hasDerivAt_invSqrtC (by linarith [(hline_re u (hsub_line (hsub_s hu))).1])).comp u hlin).congr_deriv (mul_one _)
          have hcont : ContinuousOn (fun u : ℝ => -(1 / 2 : ℂ) * (x_star + (u : ℂ))⁻¹ * invSqrtC (x_star + (u : ℂ)))
              (Set.uIcc 0 s) := by
            intro u hu
            have hre : 0 < (x_star + (u : ℂ)).re := by linarith [(hline_re u (hsub_line (hsub_s hu))).1]
            have hne : x_star + (u : ℂ) ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
            let φ : ℝ → ℂ := fun t => x_star + (t : ℂ)
            have hφ_c : ContinuousAt φ u := (continuous_const.add Complex.continuous_ofReal).continuousAt
            have hc1 : ContinuousAt (fun t : ℝ => -(1 / 2 : ℂ) * (φ t)⁻¹) u :=
              continuousAt_const.mul (hφ_c.inv₀ hne)
            have hc2 : ContinuousAt (fun t : ℝ => invSqrtC (φ t)) u :=
              ContinuousAt.comp (g := invSqrtC) (f := φ) (hasDerivAt_invSqrtC hre).continuousAt hφ_c
            exact (hc1.mul hc2).continuousWithinAt
          have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (μ := volume))
          simpa using hI.symm
        rw [hFTC]
        have hpt : ∀ u ∈ Set.uIoc 0 s,
            ‖-(1 / 2 : ℂ) * (x_star + (u : ℂ))⁻¹ * invSqrtC (x_star + (u : ℂ))‖ ≤ 2 := fun u hu => by
          have hu_in := hsub_line (hsub_s (Set.uIoc_subset_uIcc hu))
          have hz_lo : 3 / 4 ≤ ‖x_star + (u : ℂ)‖ := (hline_re u hu_in).1.trans (Complex.re_le_norm _)
          have hinv : ‖x_star + (u : ℂ)‖⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          rw [norm_mul, norm_mul, norm_neg, norm_inv]
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [hhalf]
          calc (1 / 2 : ℝ) * ‖x_star + (u : ℂ)‖⁻¹ * ‖invSqrtC (x_star + (u : ℂ))‖
              ≤ (1 / 2 : ℝ) * (4 / 3) * 2 := by gcongr; exact hinv_line_le u hu_in
            _ ≤ 2 := by norm_num
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (C := 2) hpt
      -- Factor G(x_* + s) - G_mod s!
      set w : ℂ := (k : ℂ) * (F (x_star + (s : ℂ)) - F x_star + (q / 2) * (s : ℂ) ^ 2)
      have hw_norm : ‖w‖ ≤ (k : ℝ) * |s| ^ 3 := by
        dsimp [w]; rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left hrem_bd hk_pos.le
      have hw_half : ‖w‖ ≤ 1 / 2 := hw_norm.trans (by
        have h1 : (k : ℝ) * |s| ^ 3 ≤ (k : ℝ) * δ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs_s 3) hk_pos.le
        linarith)
      have hfactor : G (x_star + (s : ℂ)) - G_mod s =
          Complex.exp ((k : ℂ) * F x_star) * Complex.exp (-(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2) *
            ((Complex.exp w - 1) * invSqrtC (x_star + (s : ℂ)) + (invSqrtC (x_star + (s : ℂ)) - invSqrtC x_star)) := by
        dsimp [G, G_mod]
        have hexp_eq : Complex.exp ((k : ℂ) * F (x_star + (s : ℂ))) =
            Complex.exp ((k : ℂ) * F x_star) * Complex.exp (-(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2) * Complex.exp w := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [w]; ring
        rw [hexp_eq]; ring
      rw [hfactor, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : ((k : ℂ) * F x_star).re = (k : ℝ) * (F x_star).re := by simp
      have hre2 : (-(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2).re = -((k : ℝ) * q.re / 2) * s ^ 2 := by
        rw [show -(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2 = -((k : ℂ) * q * (((s ^ 2 / 2 : ℝ) : ℂ))) by push_cast; ring,
          Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        ring
      rw [hre1, hre2]
      have hks2 : 0 ≤ (k : ℝ) * s ^ 2 := by positivity
      have hexp_q : Real.exp (-((k : ℝ) * q.re / 2) * s ^ 2) ≤ Real.exp (-((k : ℝ) / 5) * s ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hks2, hq_re_lo])
      have hbrack : ‖(Complex.exp w - 1) * invSqrtC (x_star + (s : ℂ)) +
          (invSqrtC (x_star + (s : ℂ)) - invSqrtC x_star)‖ ≤ 4 * (k : ℝ) * |s| ^ 3 + 2 * |s| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hinv_diff)
        rw [norm_mul]
        calc ‖Complex.exp w - 1‖ * ‖invSqrtC (x_star + (s : ℂ))‖
            ≤ (2 * ((k : ℝ) * |s| ^ 3)) * 2 :=
              mul_le_mul ((norm_cexp_sub_one_le hw_half).trans (by linarith))
                (hinv_line_le s (hsub_line hs)) (norm_nonneg _) (by positivity)
          _ = 4 * (k : ℝ) * |s| ^ 3 := by ring
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hexp_q hbrack (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hint_rhs : IntervalIntegrable (fun s : ℝ =>
        Real.exp ((k : ℝ) * (F x_star).re) * (Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * |s| ^ 3 + 2 * |s|)))
        volume (-δ) δ :=
      (by fun_prop : Continuous _).intervalIntegrable (-δ) δ
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -δ ≤ δ)
      (Filter.Eventually.of_forall fun s hs => hpt_cen s ⟨hs.1.le, hs.2⟩) hint_rhs
    rw [intervalIntegral.integral_const_mul] at h1
    -- Evaluate ∫_{-δ}^δ exp(-(k/5) s^2) * (4 k |s|^3 + 2 |s|) ds = 2 ∫_0^δ ... ≤ 110 / k!
    have hsplit_sym : ∫ s in (-δ)..δ, Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * |s| ^ 3 + 2 * |s|) =
        2 * ∫ s in (0 : ℝ)..δ, Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * s ^ 3 + 2 * s) := by
      have hcont_e : Continuous (fun s : ℝ => Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * |s| ^ 3 + 2 * |s|)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcont_e.intervalIntegrable (-δ) 0) (hcont_e.intervalIntegrable 0 δ)]
      have hneg_side : ∫ s in (-δ)..0, Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * |s| ^ 3 + 2 * |s|) =
          ∫ s in (0 : ℝ)..δ, Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * |s| ^ 3 + 2 * |s|) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun s : ℝ => Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * |s| ^ 3 + 2 * |s|)) (a := (0 : ℝ)) (b := δ)
        simp only [neg_zero, neg_sq, abs_neg] at hcomp
        exact hcomp.symm
      rw [hneg_side, two_mul]
      congr 1 <;> refine intervalIntegral.integral_congr fun s hs => ?_ <;>
        (have hs0 : 0 ≤ s := (by simpa [Set.uIcc_of_le hδ_pos.le] using hs : s ∈ Set.Icc 0 δ).1
         rw [abs_of_nonneg hs0])
    have hpos_eval : ∫ s in (0 : ℝ)..δ, Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * s ^ 3 + 2 * s) ≤ 55 / (k : ℝ) := by
      -- Exact antiderivative: F(t) = -(5 / (2 k)) * exp(-(k/5) t^2) * (4 k (t^2 + 5/k) + 2)!
      let A_ant : ℝ → ℝ := fun t => -(5 / (2 * (k : ℝ))) * Real.exp (-((k : ℝ) / 5) * t ^ 2) *
        (4 * (k : ℝ) * t ^ 2 + 22)
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) δ,
          HasDerivAt A_ant (Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * s ^ 3 + 2 * s)) s := fun s _ => by
        have hp : HasDerivAt (fun t : ℝ => -((k : ℝ) / 5) * t ^ 2) (-(2 * (k : ℝ) / 5) * s) s :=
          ((hasDerivAt_pow 2 s).const_mul (-((k : ℝ) / 5))).congr_deriv (by ring)
        have h1' : HasDerivAt (fun t : ℝ => -(5 / (2 * (k : ℝ))) * Real.exp (-((k : ℝ) / 5) * t ^ 2))
            (s * Real.exp (-((k : ℝ) / 5) * s ^ 2)) s :=
          ((hp.exp).const_mul (-(5 / (2 * (k : ℝ))))).congr_deriv (by field_simp [hk_pos.ne'])
        have h2' : HasDerivAt (fun t : ℝ => 4 * (k : ℝ) * t ^ 2 + 22) (8 * (k : ℝ) * s) s :=
          (((hasDerivAt_pow 2 s).const_mul (4 * (k : ℝ))).add_const 22).congr_deriv (by ring)
        exact (h1'.mul h2').congr_deriv (by field_simp [hk_pos.ne']; ring)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ => Real.exp (-((k : ℝ) / 5) * s ^ 2) * (4 * (k : ℝ) * s ^ 3 + 2 * s)).intervalIntegrable (μ := volume) 0 δ)
      rw [hFTC]
      have hA_neg : A_ant δ ≤ 0 := by
        dsimp [A_ant]
        have h1 : 0 ≤ (5 / (2 * (k : ℝ))) * Real.exp (-((k : ℝ) / 5) * δ ^ 2) * (4 * (k : ℝ) * δ ^ 2 + 22) := by positivity
        linarith
      have hA0 : -A_ant 0 = 55 / (k : ℝ) := by dsimp [A_ant]; simp; ring
      linarith
    rw [hsplit_sym] at h1
    calc ‖∫ s in (-δ)..δ, (G (x_star + (s : ℂ)) - G_mod s)‖
        ≤ Real.exp ((k : ℝ) * (F x_star).re) * (2 * (55 / (k : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpos_eval (by norm_num)) (Real.exp_pos _).le)
      _ = (110 / Real.sqrt (k : ℝ)) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
          have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
          field_simp [hk_pos.ne', hsk_pos.ne']; rw [hsq]; ring
      _ ≤ (1 / 100 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hsk_pos]; linarith
  -- Step 6: Evaluate ∫_{-∞}^∞ G_mod s ds = main_val via integral_gaussian_complex, and bound its tail |s| ≥ δ!
  have hfull_gauss : ∫ s : ℝ, G_mod s = main_val := by
    dsimp [G_mod, main_val]
    rw [MeasureTheory.integral_const_mul]
    have hre_pos : 0 < (((k : ℂ) * q) / 2).re := by
      have : (((k : ℂ) * q) / 2).re = (k : ℝ) * q.re / 2 := by simp
      rw [this]; positivity
    have hg := integral_gaussian_complex hre_pos
    have hrew : (fun s : ℝ => Complex.exp (-(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2)) =
        fun s : ℝ => Complex.exp (-(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2) := rfl
    rw [hg, mul_assoc]
  have hgauss_tail_diff : ‖(∫ s in (-δ)..δ, G_mod s) - main_val‖ ≤
      (1 / 100 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
    rw [← hfull_gauss]
    have hGmod_int : Integrable G_mod volume := by
      dsimp [G_mod]
      have hre_pos : 0 < (((k : ℂ) * q) / 2).re := by
        have : (((k : ℂ) * q) / 2).re = (k : ℝ) * q.re / 2 := by simp
        rw [this]; positivity
      exact (integrable_cexp_neg_mul_sq hre_pos).const_mul _
    -- Rewrite ∫_{-δ}^δ G_mod - ∫ G_mod = -(∫_{Iic (-δ)} G_mod + ∫_{Ioi δ} G_mod)!
    have hsplit_all : (∫ s : ℝ, G_mod s) =
        (∫ s in Set.Iic (-δ), G_mod s) + (∫ s in Set.Ioc (-δ) δ, G_mod s) + (∫ s in Set.Ioi δ, G_mod s) := by
      have h1 : (Set.univ : Set ℝ) = (Set.Iic (-δ) ∪ Set.Ioc (-δ) δ) ∪ Set.Ioi δ := by
        ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, true_iff]
        rcases le_or_gt s (-δ) with h | h
        · exact Or.inl (Or.inl h)
        · rcases le_or_gt s δ with h2 | h2
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr h2
      rw [← MeasureTheory.setIntegral_univ, h1,
        MeasureTheory.setIntegral_union
          (Set.disjoint_left.mpr fun s hs1 hs2 => by
            simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi] at hs1 hs2
            rcases hs1 with h | h <;> linarith)
          measurableSet_Ioi hGmod_int.integrableOn hGmod_int.integrableOn,
        MeasureTheory.setIntegral_union
          (Set.disjoint_left.mpr fun s hs1 hs2 => by
            simp only [Set.mem_Iic, Set.mem_Ioc] at hs1 hs2; linarith)
          measurableSet_Ioc hGmod_int.integrableOn hGmod_int.integrableOn]
    have hIoc_eq : ∫ s in (-δ)..δ, G_mod s = ∫ s in Set.Ioc (-δ) δ, G_mod s :=
      intervalIntegral.integral_of_le (by linarith)
    have hsub_eq : (∫ s in (-δ)..δ, G_mod s) - ∫ s : ℝ, G_mod s =
        -((∫ s in Set.Iic (-δ), G_mod s) + ∫ s in Set.Ioi δ, G_mod s) := by
      rw [hIoc_eq, hsplit_all]; ring
    rw [hsub_eq, norm_neg]
    have hGmod_pt : ∀ s : ℝ, ‖G_mod s‖ ≤
        2 * Real.exp ((k : ℝ) * (F x_star).re) * Real.exp (-((k : ℝ) / 24) * s ^ 2) := fun s => by
      dsimp [G_mod]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : ((k : ℂ) * F x_star).re = (k : ℝ) * (F x_star).re := by simp
      have hre2 : (-(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2).re = -((k : ℝ) * q.re / 2) * s ^ 2 := by
        rw [show -(((k : ℂ) * q) / 2) * (s : ℂ) ^ 2 = -((k : ℂ) * q * (((s ^ 2 / 2 : ℝ) : ℂ))) by push_cast; ring,
          Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        ring
      rw [hre1, hre2]
      have hinv_le : ‖invSqrtC x_star‖ ≤ 2 := by
        have h1 := hinv_line_le 0 ⟨by linarith, by linarith⟩
        simpa using h1
      have hks2 : 0 ≤ (k : ℝ) * s ^ 2 := by positivity
      have hexp_le : Real.exp (-((k : ℝ) * q.re / 2) * s ^ 2) ≤ Real.exp (-((k : ℝ) / 24) * s ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hks2, hq_re_lo])
      calc Real.exp ((k : ℝ) * (F x_star).re) * ‖invSqrtC x_star‖ * Real.exp (-((k : ℝ) * q.re / 2) * s ^ 2)
          ≤ Real.exp ((k : ℝ) * (F x_star).re) * 2 * Real.exp (-((k : ℝ) / 24) * s ^ 2) := by gcongr
        _ = 2 * Real.exp ((k : ℝ) * (F x_star).re) * Real.exp (-((k : ℝ) / 24) * s ^ 2) := by ring
    have hdom_int : Integrable (fun s : ℝ => Real.exp (-((k : ℝ) / 24) * s ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hIoi_tail : ∫ s in Set.Ioi δ, Real.exp (-((k : ℝ) / 24) * s ^ 2) ≤
        (1 / (2 * Real.sqrt (k : ℝ))) * Real.exp (-24) := by
      have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi δ hdom_int.integrableOn Filter.tendsto_id
      exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨δ, fun b hb => hgauss_tail_pos b hb⟩)
    have hIic_tail : ∫ s in Set.Iic (-δ), Real.exp (-((k : ℝ) / 24) * s ^ 2) ≤
        (1 / (2 * Real.sqrt (k : ℝ))) * Real.exp (-24) := by
      have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (-δ) hdom_int.integrableOn Filter.tendsto_id
      refine le_of_tendsto hlim (Filter.eventually_atBot.mpr ⟨-δ, fun a ha => ?_⟩)
      have hsym : ∫ s in a..(-δ), Real.exp (-((k : ℝ) / 24) * s ^ 2) =
          ∫ s in δ..(-a), Real.exp (-((k : ℝ) / 24) * s ^ 2) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun s : ℝ => Real.exp (-((k : ℝ) / 24) * s ^ 2)) (a := δ) (b := -a)
        simp only [neg_neg, neg_sq] at hcomp
        exact hcomp.symm
      dsimp only [id_eq]
      rw [hsym]
      exact hgauss_tail_pos (-a) (by linarith)
    have hbd_Ioi : ‖∫ s in Set.Ioi δ, G_mod s‖ ≤
        (1 / 200 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
      have h1 : ‖∫ s in Set.Ioi δ, G_mod s‖ ≤
          ∫ s in Set.Ioi δ, 2 * Real.exp ((k : ℝ) * (F x_star).re) * Real.exp (-((k : ℝ) / 24) * s ^ 2) :=
        (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.setIntegral_mono_on hGmod_int.norm.integrableOn (hdom_int.const_mul _).integrableOn
            measurableSet_Ioi fun s _ => hGmod_pt s)
      rw [MeasureTheory.integral_const_mul (2 * Real.exp ((k : ℝ) * (F x_star).re))] at h1
      calc ‖∫ s in Set.Ioi δ, G_mod s‖
          ≤ 2 * Real.exp ((k : ℝ) * (F x_star).re) * ((1 / (2 * Real.sqrt (k : ℝ))) * Real.exp (-24)) :=
            h1.trans (mul_le_mul_of_nonneg_left hIoi_tail (by positivity))
        _ = Real.exp (-24) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by ring
        _ ≤ (1 / 200 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp_neg24 (by positivity)
    have hbd_Iic : ‖∫ s in Set.Iic (-δ), G_mod s‖ ≤
        (1 / 200 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
      have h1 : ‖∫ s in Set.Iic (-δ), G_mod s‖ ≤
          ∫ s in Set.Iic (-δ), 2 * Real.exp ((k : ℝ) * (F x_star).re) * Real.exp (-((k : ℝ) / 24) * s ^ 2) :=
        (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.setIntegral_mono_on hGmod_int.norm.integrableOn (hdom_int.const_mul _).integrableOn
            measurableSet_Iic fun s _ => hGmod_pt s)
      rw [MeasureTheory.integral_const_mul (2 * Real.exp ((k : ℝ) * (F x_star).re))] at h1
      calc ‖∫ s in Set.Iic (-δ), G_mod s‖
          ≤ 2 * Real.exp ((k : ℝ) * (F x_star).re) * ((1 / (2 * Real.sqrt (k : ℝ))) * Real.exp (-24)) :=
            h1.trans (mul_le_mul_of_nonneg_left hIic_tail (by positivity))
        _ = Real.exp (-24) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by ring
        _ ≤ (1 / 200 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp_neg24 (by positivity)
    exact (norm_add_le _ _).trans (by linarith)
  -- Step 7: Combine all pieces!
  have hsplit_horiz : (∫ s in sL..sR, G (x_star + (s : ℂ))) =
      (∫ s in sL..(-δ), G (x_star + (s : ℂ))) +
      (∫ s in (-δ)..δ, G (x_star + (s : ℂ))) +
      (∫ s in δ..sR, G (x_star + (s : ℂ))) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := sL) (b := -δ) (c := δ)
      ((hG_line_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable (μ := volume))
      ((hG_line_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (a := sL) (b := δ) (c := sR)
      ((hG_line_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable (μ := volume))
      ((hG_line_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable (μ := volume))
    rw [← h2, ← h1]
  have hvert_vs_main : (2 / 100 : ℝ) * Real.exp (-((k : ℝ) / 100)) ≤
      (1 / 100 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
    have hreF_lo : -(2 * ε) ≤ (F x_star).re := by
      have := Complex.abs_re_le_norm (F x_star)
      linarith [(abs_le.mp (this.trans hF_star_bd)).1]
    have hsk_exp : 2 * Real.sqrt (k : ℝ) ≤ Real.exp ((k : ℝ) / 200) := by
      have h1 : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by rw [Real.sqrt_le_left hk_pos.le]; nlinarith
      have h2 := Real.pow_div_factorial_le_exp ((k : ℝ) / 200) (by positivity) 2
      norm_num [Nat.factorial] at h2
      nlinarith
    have hstep : 2 * Real.sqrt (k : ℝ) * Real.exp (-((k : ℝ) / 100)) ≤ Real.exp ((k : ℝ) * (F x_star).re) := by
      calc 2 * Real.sqrt (k : ℝ) * Real.exp (-((k : ℝ) / 100))
          ≤ Real.exp ((k : ℝ) / 200) * Real.exp (-((k : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_right hsk_exp (Real.exp_pos _).le
        _ = Real.exp (-((k : ℝ) / 200)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((k : ℝ) * (F x_star).re) := Real.exp_le_exp.mpr (by nlinarith)
    rw [show (1 / 100 : ℝ) * (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) =
        Real.exp ((k : ℝ) * (F x_star).re) / (100 * Real.sqrt (k : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨x_star, hx_mem, hx_fix, hx_dist, ?_, hF_star_bd, ?_⟩
  · simpa [hq_def] using hq_near
  · have hrew_diff : (∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ), G (x : ℂ)) - main_val =
        ((∫ s in (-δ)..δ, G (x_star + (s : ℂ))) - ∫ s in (-δ)..δ, G_mod s) +
        ((∫ s in (-δ)..δ, G_mod s) - main_val) +
        (∫ s in sL..(-δ), G (x_star + (s : ℂ))) +
        (∫ s in δ..sR, G (x_star + (s : ℂ))) -
        Complex.I * ((∫ y in (0 : ℝ)..b_star, G (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (0 : ℝ)..b_star, G (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      rw [hdeform, hhoriz_shift, hsplit_horiz]; ring
    rw [← hq_def]
    change ‖(∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ), G (x : ℂ)) - main_val‖ ≤ (1 / 10 : ℝ) * ‖main_val‖
    rw [hrew_diff]
    have hV_tot : ‖Complex.I * ((∫ y in (0 : ℝ)..b_star, G (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (0 : ℝ)..b_star, G (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        (2 / 100 : ℝ) * Real.exp (-((k : ℝ) / 100)) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_sub_le _ _).trans (by linarith [hvert_bd (5 / 4) (Or.inr rfl), hvert_bd (3 / 4) (Or.inl rfl)])
    have htri : ‖((∫ s in (-δ)..δ, G (x_star + (s : ℂ))) - ∫ s in (-δ)..δ, G_mod s) +
        ((∫ s in (-δ)..δ, G_mod s) - main_val) +
        (∫ s in sL..(-δ), G (x_star + (s : ℂ))) +
        (∫ s in δ..sR, G (x_star + (s : ℂ))) -
        Complex.I * ((∫ y in (0 : ℝ)..b_star, G (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (0 : ℝ)..b_star, G (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        (1 / 100 + 1 / 100 + 1 / 200 + 1 / 200 + 1 / 100 : ℝ) *
          (Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ)) := by
      have h1 := norm_sub_le
        (((∫ s in (-δ)..δ, G (x_star + (s : ℂ))) - ∫ s in (-δ)..δ, G_mod s) +
          ((∫ s in (-δ)..δ, G_mod s) - main_val) +
          (∫ s in sL..(-δ), G (x_star + (s : ℂ))) +
          (∫ s in δ..sR, G (x_star + (s : ℂ))))
        (Complex.I * ((∫ y in (0 : ℝ)..b_star, G (((5 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (0 : ℝ)..b_star, G (((3 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
      have h2 := norm_add_le
        (((∫ s in (-δ)..δ, G (x_star + (s : ℂ))) - ∫ s in (-δ)..δ, G_mod s) +
          ((∫ s in (-δ)..δ, G_mod s) - main_val) +
          (∫ s in sL..(-δ), G (x_star + (s : ℂ))))
        (∫ s in δ..sR, G (x_star + (s : ℂ)))
      have h3 := norm_add_le
        (((∫ s in (-δ)..δ, G (x_star + (s : ℂ))) - ∫ s in (-δ)..δ, G_mod s) +
          ((∫ s in (-δ)..δ, G_mod s) - main_val))
        (∫ s in sL..(-δ), G (x_star + (s : ℂ)))
      have h4 := norm_add_le
        ((∫ s in (-δ)..δ, G (x_star + (s : ℂ))) - ∫ s in (-δ)..δ, G_mod s)
        ((∫ s in (-δ)..δ, G_mod s) - main_val)
      linarith
    have hX_nn : 0 ≤ Real.exp ((k : ℝ) * (F x_star).re) / Real.sqrt (k : ℝ) := by positivity
    linarith [htri, hmain_lo, hX_nn]

/-! ### Part 4: Theorem 3.2(iii) (`thm:complex-zerofree`) & Cauchy Truncation (`eq:WB-truncation`) -/

/-- Complex `1 / 2` power perturbation: for `‖z - 1‖ ≤ 1/4`, `‖z ^ (1 / 2 : ℂ) - 1‖ ≤ ‖z - 1‖`. -/
lemma norm_cpow_half_sub_one_le {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) :
    ‖z ^ (1 / 2 : ℂ) - 1‖ ≤ ‖z - 1‖ := by
  have hne : z ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hz; linarith
  have hcpow : z ^ (1 / 2 : ℂ) = Complex.exp ((1 / 2 : ℂ) * Complex.log z) := by
    rw [Complex.cpow_def_of_ne_zero hne, mul_comm]
  rw [hcpow]
  -- ‖log z‖ ≤ (4/3) * ‖z - 1‖ (since ‖z - 1‖ ≤ 1/4)!
  have hlog_bd : ‖Complex.log z‖ ≤ (4 / 3 : ℝ) * ‖z - 1‖ := by
    set u := z - 1
    have hz_eq : z = 1 + u := by dsimp [u]; ring
    rw [hz_eq]
    have hlog_int : Complex.log (1 + u) = ∫ s in (0 : ℝ)..1, u / (1 + (s : ℂ) * u) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Complex.log (1 + (t : ℂ) * u)) (u / (1 + (s : ℂ) * u)) s := fun s hs => by
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
        have hslit : 1 + (s : ℂ) * u ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 4 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1]; nlinarith [hs'.1, hs'.2, hz, norm_nonneg u]
          have hre := Complex.abs_re_le_norm ((s : ℂ) * u)
          simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp (hre.trans h1)).1]
        have hlin : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * u) u s := by
          have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * u) u s := by
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
              (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const u
          exact h0.const_add (1 : ℂ)
        exact ((Complex.hasDerivAt_log hslit).comp s hlin).congr_deriv (by rw [mul_comm, ← div_eq_mul_inv])
      have hcont : ContinuousOn (fun s : ℝ => u / (1 + (s : ℂ) * u)) (Set.Icc 0 1) := by
        refine continuousOn_const.div (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
        intro s hs h0
        have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.1, hs.2, hz, norm_nonneg u]
        have h2 : 3 / 4 ≤ ‖1 + (s : ℂ) * u‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
          rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
        rw [h0, norm_zero] at h2; linarith
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable).symm
    rw [hlog_int]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖u / (1 + (s : ℂ) * u)‖ ≤ (4 / 3 : ℝ) * ‖u‖ := fun s hs => by
      have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
      have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1.le]; nlinarith [hs'.1, hs'.2, hz, norm_nonneg u]
      have h2 : 3 / 4 ≤ ‖1 + (s : ℂ) * u‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
        rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
      rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg u]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := (4 / 3 : ℝ) * ‖u‖) hpt
  set w : ℂ := (1 / 2 : ℂ) * Complex.log z
  have hw_le : ‖w‖ ≤ (2 / 3 : ℝ) * ‖z - 1‖ := by
    dsimp [w]; rw [norm_mul]; have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]; linarith
  have hw_sixth : ‖w‖ ≤ 1 / 6 := by linarith
  have hexp_int : Complex.exp w - 1 = ∫ s in (0 : ℝ)..1, w * Complex.exp ((s : ℂ) * w) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w)) (w * Complex.exp ((s : ℂ) * w)) s := fun s _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w s := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
      exact (Complex.hasDerivAt_exp _).comp s h1 |>.congr_deriv (by ring)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable (μ := volume) 0 1)
    simpa using hFTC.symm
  have hexp_sixth : Real.exp (1 / 6 : ℝ) ≤ 3 / 2 := by
    have h6 : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    have he := Real.exp_one_lt_d9
    by_contra hlt; push Not at hlt
    have hpow : (3 / 2 : ℝ) ^ 6 < (Real.exp (1 / 6 : ℝ)) ^ 6 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    rw [h6] at hpow; norm_num at hpow; linarith
  rw [hexp_int]
  have hpt2 : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖w * Complex.exp ((s : ℂ) * w)‖ ≤ (3 / 2 : ℝ) * ‖w‖ := fun s hs => by
    have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
    rw [norm_mul, Complex.norm_exp]
    have hre : ((s : ℂ) * w).re ≤ 1 / 6 := by
      calc ((s : ℂ) * w).re ≤ ‖(s : ℂ) * w‖ := Complex.re_le_norm _
        _ = s * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1.le]
        _ ≤ 1 * (1 / 6) := mul_le_mul hs'.2 hw_sixth (norm_nonneg w) zero_le_one
        _ = 1 / 6 := one_mul _
    calc ‖w‖ * Real.exp ((s : ℂ) * w).re ≤ ‖w‖ * Real.exp (1 / 6) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg w)
      _ ≤ ‖w‖ * (3 / 2) := mul_le_mul_of_nonneg_left hexp_sixth (norm_nonneg w)
      _ = (3 / 2 : ℝ) * ‖w‖ := mul_comm _ _
  have hbd : ‖∫ s in (0 : ℝ)..1, w * Complex.exp ((s : ℂ) * w)‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := (3 / 2 : ℝ) * ‖w‖) hpt2
  linarith

set_option maxHeartbeats 1600000 in
/-- **Theorem 3.2(iii) (`thm:complex-zerofree`, part (iii))**:
    Under the hypotheses of Theorem 3.2, for every `ε > 0`, there exists `N₀` such that for all
    `N ≥ N₀`, even `k = 2m` with `N/2 ≤ k ≤ 2N`, `N^κ ≤ r ≤ √N`, `0 ≤ H ≤ √N`, and every matrix `B`
    satisfying `IsComplexZeroFreeMat B r H C₀`:
    - `normPmPoly B t ≠ 0` for all `t ∈ Metric.closedBall 0 (r^η)`,
    - the canonical holomorphic logarithm
      `logWB t := ∫ s in 0..1, (deriv (normPmPoly B) (s t) * t) / normPmPoly B (s t)`
      satisfies `logWB 0 = 0`, `Complex.exp (logWB t) = normPmPoly B t`,
      `DifferentiableOn ℂ logWB (Metric.ball 0 (r^η))`, and
      `∀ t ∈ Metric.closedBall 0 (r^η), ‖logWB t‖ ≤ ε * (k : ℝ)`. -/
theorem theorem_3_2_part_iii
    {κ C₀ η : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1 / 2) (hC₀ : 0 < C₀)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1 / 100000)
    (hη_le2 : η ≤ 1 / (100 * (Nat.ceil (4 / κ) : ℝ))) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ (N m : ℕ) (r H : ℝ) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
      N₀ ≤ N → (N : ℝ) / 2 ≤ ((2 * m : ℕ) : ℝ) → ((2 * m : ℕ) : ℝ) ≤ 2 * (N : ℝ) →
      (N : ℝ) ^ κ ≤ r → r ≤ Real.sqrt (N : ℝ) → 0 ≤ H → H ≤ Real.sqrt (N : ℝ) →
      IsComplexZeroFreeMat B r H C₀ →
      let R_w : ℝ := r ^ η
      let logWB : ℂ → ℂ := fun t =>
        ∫ s in (0 : ℝ)..1, (deriv (normPmPoly B) ((s : ℂ) * t) * t) / normPmPoly B ((s : ℂ) * t)
      (∀ t ∈ Metric.closedBall (0 : ℂ) R_w, normPmPoly B t ≠ 0) ∧
      logWB 0 = 0 ∧
      (∀ t ∈ Metric.closedBall (0 : ℂ) R_w, Complex.exp (logWB t) = normPmPoly B t) ∧
      DifferentiableOn ℂ logWB (Metric.ball (0 : ℂ) R_w) ∧
      (∀ t ∈ Metric.closedBall (0 : ℂ) R_w, ‖logWB t‖ ≤ ε * ((2 * m : ℕ) : ℝ)) := by
  intro ε hε
  let ε₁ : ℝ := min (ε / 4) (1 / 10000)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le1 : ε₁ ≤ ε / 4 := min_le_left _ _
  have hε₁_le2 : ε₁ ≤ 1 / 10000 := min_le_right _ _
  obtain ⟨N₁, hpart2⟩ := theorem_3_2_part_ii hκ_pos hκ_le hC₀ hη_pos hη_le1 hη_le2 ε₁ hε₁_pos
  -- Pick N₀ ≥ max N₁ (2 * 10^10) large enough so that:
  -- (1) (N₀^κ)^η ≥ exp(65) (so r^η ≤ r^(2η) * exp(-65) and 2 r^η < r^(2η)),
  -- (2) 2 ≤ (ε / 4) * (N₀ / 2).
  let N_exp : ℕ := Nat.ceil (Real.exp (65 / (κ * η))) + 1
  let N_lin : ℕ := Nat.ceil (16 / ε) + 1
  let N₀ : ℕ := max (max N₁ (2 * 10 ^ 10)) (max N_exp N_lin)
  refine ⟨N₀, fun N m r H B hN hk_lo hk_hi hr_lo hr_hi hH_nn hH_hi hB => ?_⟩
  intro R_w logWB
  let k : ℕ := 2 * m
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_big : 2 * 10 ^ 10 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hk_big : 10 ^ 10 ≤ k := by
    have : (10 ^ 10 : ℝ) ≤ (k : ℝ) := by
      have h1 : (2 * 10 ^ 10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
      linarith
    exact_mod_cast this
  have hk_big_R : (10 ^ 10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_big
  have hm_big : 1000000 ≤ m := by dsimp [k] at hk_big; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 * 10 ^ 10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
    linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos κ) hr_lo
  have hRw_ge : Real.exp 65 ≤ R_w := by
    have hN_ge_exp : Real.exp (65 / (κ * η)) ≤ (N : ℝ) := by
      have h1 : N_exp ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have h2 : Real.exp (65 / (κ * η)) ≤ (N_exp : ℝ) := by
        dsimp [N_exp]; push_cast; linarith [Nat.le_ceil (Real.exp (65 / (κ * η)))]
      exact h2.trans (by exact_mod_cast h1)
    have hstep : Real.exp 65 = (Real.exp (65 / (κ * η))) ^ (κ * η) := by
      rw [← Real.exp_mul]; congr 1; field_simp [hκ_pos.ne', hη_pos.ne']
    rw [hstep]
    calc (Real.exp (65 / (κ * η))) ^ (κ * η)
        ≤ (N : ℝ) ^ (κ * η) := Real.rpow_le_rpow (Real.exp_pos _).le hN_ge_exp (by positivity)
      _ = ((N : ℝ) ^ κ) ^ η := Real.rpow_mul hN_pos.le κ η
      _ ≤ r ^ η := Real.rpow_le_rpow (Real.rpow_pos_of_pos hN_pos κ).le hr_lo hη_pos.le
  have hRw_pos : 0 < R_w := Real.rpow_pos_of_pos hr_pos η
  -- Apply Theorem 3.2(ii) to get zero-free logRB on closedBall 0 (r^(2η))!
  set R_rad : ℝ := r ^ (2 * η)
  have hRrad_eq : R_rad = R_w * R_w := by
    dsimp [R_rad, R_w]
    rw [show (2 : ℝ) * η = η + η by ring, Real.rpow_add hr_pos]
  have hRrad_pos : 0 < R_rad := Real.rpow_pos_of_pos hr_pos _
  have hRw_le_tail : R_w ≤ R_rad * Real.exp (-64) := by
    rw [hRrad_eq, mul_assoc, Real.exp_neg, ← div_eq_mul_inv, le_mul_iff_one_le_right hRw_pos,
      one_le_div (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (by norm_num)).trans hRw_ge
  have ⟨hRB_ne, hlogRB0, hlogRB_exp, hlogRB_diff, hlogRB_bd⟩ :=
    hpart2 N k r H B hN1 ⟨m, by dsimp [k]; omega⟩ hk_lo hk_hi hr_lo hr_hi hH_nn hH_hi hB
  set logRB : ℂ → ℂ := fun z =>
    ∫ t in (0 : ℝ)..1, (deriv (matchingPoly B) ((t : ℂ) * z) * z) / matchingPoly B ((t : ℂ) * z)
  have hRB_norm_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) R_rad, ‖matchingPoly B z‖ ≤ Real.exp (ε₁ * (k : ℝ)) := by
    intro z hz
    rw [← hlogRB_exp z hz, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hlogRB_bd z hz))
  -- Exact Inverse-Gamma representation + central/outer split!
  let J_k : ℝ := ∫ x in Set.Ioi (0 : ℝ), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))
  have ⟨hJk_int, hJk_lo, hJk_hi⟩ := centered_gamma_normalizer_bounds (k := k) (by omega)
  have hJk_pos : 0 < J_k := lt_of_lt_of_le (by positivity) hJk_lo
  -- Also evaluate J_k via central_saddle_laplace_bound at h = 0!
  have hJk_asymp : |J_k - Real.sqrt (4 * Real.pi / (k : ℝ))| ≤ (1 / 5 : ℝ) * Real.sqrt (4 * Real.pi / (k : ℝ)) := by
    have h0 := central_saddle_laplace_bound (k := k) hk_big (h := fun _ => 0) (ε := 0) le_rfl (by norm_num)
      (differentiableOn_const 0) (fun _ _ => by simp)
    obtain ⟨x0, _, _, hx0_dist, _, _, hcen0⟩ := h0
    have hx0_eq : x0 = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
    subst hx0_eq
    have hF0 : psiGammaC 1 + (0 : ℂ) = 0 := by simp [psiGammaC]
    have hi0 : invSqrtC 1 = 1 := by simp [invSqrtC]
    have hd2_0 : iteratedDeriv 2 (fun _ : ℂ => (0 : ℂ)) 1 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; simp [deriv_const]
    have hmain0 : Complex.exp ((k : ℂ) * (psiGammaC 1 + 0)) * invSqrtC 1 *
        (((Real.pi : ℂ) / (((k : ℂ) * ((1 / 2 : ℂ) * (1 : ℂ)⁻¹ ^ 2 - iteratedDeriv 2 (fun _ : ℂ => (0 : ℂ)) 1)) / 2)) ^ (1 / 2 : ℂ)) =
        ((Real.sqrt (4 * Real.pi / (k : ℝ)) : ℝ) : ℂ) := by
      rw [hF0, hi0, hd2_0, mul_zero, Complex.exp_zero, one_mul, one_mul]
      have harg : (Real.pi : ℂ) / (((k : ℂ) * ((1 / 2 : ℂ) * (1 : ℂ)⁻¹ ^ 2 - 0)) / 2) =
          ((4 * Real.pi / (k : ℝ) : ℝ) : ℂ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      rw [harg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [hmain0] at hcen0
    -- Match real central integral of J_k with complex central integral!
    have hcen_eq : (∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ),
        Complex.exp ((k : ℂ) * (psiGammaC (x : ℂ) + 0)) * invSqrtC (x : ℂ)) =
        ((∫ x in Set.Icc (3 / 4 : ℝ) (5 / 4), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hcongr : Set.EqOn (fun x : ℝ => Complex.exp ((k : ℂ) * (psiGammaC (x : ℂ) + 0)) * invSqrtC (x : ℂ))
          (fun x : ℝ => ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (Set.Icc (3 / 4) (5 / 4)) := by
        intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        dsimp only
        rw [add_zero, psiGammaC_ofReal hx0, invSqrtC_ofReal hx0]
        push_cast; rfl
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr]
      exact Complex.ofRealCLM.integral_comp_comm
        (hJk_int.mono_set fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])
    rw [hcen_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hcen0
    -- Outer part of J_k is ≤ J_k * exp(-k / 500) (from gamma_outer_tail_le at t = 0)!
    have hout0 := gamma_outer_tail_le hm_big B (0 : ℂ) hRrad_pos hε₁_pos (by linarith) (by simp; positivity) hRB_norm_bd
    dsimp only at hout0
    have hmatch0 : ∀ x : ℝ, matchingPoly B ((0 : ℂ) / (x : ℂ)) = 1 := fun x => by
      rw [zero_div, matchingPoly_eq_sum_coeff]
      rw [Finset.sum_eq_single 0]
      · rw [pow_zero, one_mul]
        unfold matchingPolyCoeff
        have h1 : (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (fun S => IsMatching S ∧ S.card = 0) = {∅} := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ ⟨by simp, by simp⟩, h⟩⟩
        rw [h1, Finset.sum_singleton]; simp
      · intro i _ hi0; simp [zero_pow hi0]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim
    let outer : Set ℝ := Set.Ioo (0 : ℝ) (3 / 4) ∪ Set.Ioi (5 / 4)
    have houter_eq : (∫ x in outer, ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        matchingPoly B ((0 : ℂ) / (x : ℂ))) =
        ((∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      simp_rw [hmatch0, mul_one]
      exact Complex.ofRealCLM.integral_comp_comm
        (hJk_int.mono_set fun x hx => by
          rcases hx with h | h
          · exact h.1
          · simp only [Set.mem_Ioi] at h ⊢; linarith)
    rw [houter_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hJk_pos.le)
        (MeasureTheory.setIntegral_nonneg (measurableSet_Ioo.union measurableSet_Ioi)
          fun x hx => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by rcases hx with h | h <;> [exact h.1.le; exact by simp only [Set.mem_Ioi] at h; linarith]) _)))] at hout0
    -- Split J_k = ∫_{Icc 3/4 5/4} + ∫_{outer}!
    have hJk_split : J_k = (∫ x in Set.Icc (3 / 4 : ℝ) (5 / 4), Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))) +
        ∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Icc (3 / 4 : ℝ) (5 / 4) ∪ outer := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Icc, outer, Set.mem_Ioo]
        constructor
        · intro hx0
          by_cases h1 : x < 3 / 4
          · exact Or.inr (Or.inl ⟨hx0, h1⟩)
          · by_cases h2 : x ≤ 5 / 4
            · exact Or.inl ⟨by linarith, h2⟩
            · exact Or.inr (Or.inr (by linarith))
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | h1) <;> linarith
      have hdisj : Disjoint (Set.Icc (3 / 4 : ℝ) (5 / 4)) outer :=
        Set.disjoint_left.mpr fun x h1 h2 => by
          rcases h2 with h | h
          · linarith [h1.1, h.2]
          · simp only [Set.mem_Ioi] at h; linarith [h1.2]
      dsimp [J_k]
      rw [hunion, MeasureTheory.setIntegral_union hdisj (measurableSet_Ioo.union measurableSet_Ioi)
        (hJk_int.mono_set fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])
        (hJk_int.mono_set fun x hx => by rcases hx with h | h; exact h.1; simp only [Set.mem_Ioi] at h ⊢; linarith)]
    have hout_le : ∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) ≤
        (1 / 10 : ℝ) * Real.sqrt (4 * Real.pi / (k : ℝ)) := by
      have h1 : ∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) ≤ J_k * Real.exp (-((k : ℝ) / 500)) := by
        have := mul_le_mul_of_nonneg_left hout0 hJk_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hJk_pos.ne', one_mul] at this
      have hexp_tiny : 4 * Real.exp (-((k : ℝ) / 500)) ≤ (1 / 10 : ℝ) * Real.sqrt (4 * Real.pi / (k : ℝ)) := by
        have hsqrt_lo : 2 / Real.sqrt (k : ℝ) ≤ Real.sqrt (4 * Real.pi / (k : ℝ)) := by
          rw [show (2 : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (4 / (k : ℝ)) from by
            rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hk_pos.le)
        have h2 : 4 * Real.exp (-((k : ℝ) / 500)) ≤ (1 / 5 : ℝ) / Real.sqrt (k : ℝ) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (Real.sqrt_pos.mpr hk_pos)]
          have hsk_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by rw [Real.sqrt_le_left hk_pos.le]; nlinarith [hk_big_R]
          have hexp2 := Real.pow_div_factorial_le_exp ((k : ℝ) / 500) (by positivity) 2
          norm_num [Nat.factorial] at hexp2
          nlinarith [hk_big_R]
        calc 4 * Real.exp (-((k : ℝ) / 500))
            ≤ (1 / 5 : ℝ) / Real.sqrt (k : ℝ) := h2
          _ = (1 / 10 : ℝ) * (2 / Real.sqrt (k : ℝ)) := by ring
          _ ≤ (1 / 10 : ℝ) * Real.sqrt (4 * Real.pi / (k : ℝ)) := by gcongr
      exact h1.trans ((mul_le_mul_of_nonneg_right hJk_hi (Real.exp_pos _).le).trans hexp_tiny)
    have hcen_abs := abs_le.mp hcen0
    have hout_nn : 0 ≤ ∫ x in outer, Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) :=
      MeasureTheory.setIntegral_nonneg (measurableSet_Ioo.union measurableSet_Ioi) fun x hx =>
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by rcases hx with h | h <;> [exact h.1.le; exact by simp only [Set.mem_Ioi] at h; linarith]) _)
    rw [hJk_split]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- For EVERY t ∈ closedBall 0 R_w, define h_t(x) = (1/k) * logRB(t / x) and extract unique saddle point x_*(t)!
  let h_fam : ℂ → ℂ → ℂ := fun t x => ((k : ℂ)⁻¹) * logRB (t / x)
  have hh_fam_prop : ∀ t ∈ Metric.closedBall (0 : ℂ) R_w,
      DifferentiableOn ℂ (h_fam t) (Metric.ball (1 : ℂ) (3 / 4)) ∧
      (∀ x ∈ Metric.closedBall (1 : ℂ) (1 / 2), ‖h_fam t x‖ ≤ ε₁) := by
    intro t ht
    have ht_le : ‖t‖ ≤ R_w := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
    have hdiv_mem : ∀ x ∈ Metric.ball (1 : ℂ) (3 / 4), t / x ∈ Metric.ball (0 : ℂ) R_rad := fun x hx => by
      have hx_lo : 1 / 4 < ‖x‖ := by
        have h1 : ‖x - 1‖ < 3 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have h2 := norm_sub_norm_le (1 : ℂ) x
        rw [norm_one, norm_sub_rev] at h2; linarith
      rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_iff₀ (by linarith)]
      have h4Rw : 4 * R_w < R_rad := by
        rw [hRrad_eq]
        have h4 : (4 : ℝ) < R_w := lt_of_lt_of_le (by
          have := Real.add_one_le_exp (65 : ℝ); linarith) hRw_ge
        nlinarith
      nlinarith
    constructor
    · intro x hx
      have hx_ne : x ≠ 0 := by
        have h1 : ‖x - 1‖ < 3 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at h1; linarith
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => t / w) x := (differentiableAt_const t).div differentiableAt_id hx_ne
      have hd2 : DifferentiableAt ℂ logRB (t / x) :=
        hlogRB_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hdiv_mem x hx))
      exact ((hd2.comp x hd1).const_mul ((k : ℂ)⁻¹)).differentiableWithinAt
    · intro x hx
      have hmem : t / x ∈ Metric.closedBall (0 : ℂ) R_rad :=
        Metric.ball_subset_closedBall (hdiv_mem x (Metric.closedBall_subset_ball (by norm_num) hx))
      dsimp [h_fam]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := hlogRB_bd (t / x) hmem
      rw [← div_eq_inv_mul, div_le_iff₀ hk_pos]; linarith
  -- Choose canonical saddle point x_star t for every t ∈ closedBall 0 R_w!
  have hsaddle_all : ∀ t ∈ Metric.closedBall (0 : ℂ) R_w,
      ∃ x_star ∈ Metric.closedBall (1 : ℂ) (1 / 8),
        x_star = 1 + 2 * x_star * deriv (h_fam t) x_star ∧
        ‖x_star - 1‖ ≤ 9 * ε₁ ∧
        ‖psiGammaC x_star + h_fam t x_star‖ ≤ 2 * ε₁ ∧
        ‖normPmPoly B t * Complex.exp (-((k : ℂ) * (psiGammaC x_star + h_fam t x_star))) - 1‖ ≤ 2 / 3 := by
    intro t ht
    have ⟨hdiff_t, hbd_t⟩ := hh_fam_prop t ht
    obtain ⟨x_star, hx_mem, hx_fix, hx_dist, hq_near, hF_bd, hcen_bd⟩ :=
      central_saddle_laplace_bound hk_big hε₁_pos.le hε₁_le2 hdiff_t hbd_t
    set q : ℂ := (1 / 2 : ℂ) * x_star⁻¹ ^ 2 - iteratedDeriv 2 (h_fam t) x_star
    set F_star : ℂ := psiGammaC x_star + h_fam t x_star
    set main_val : ℂ := Complex.exp ((k : ℂ) * F_star) * invSqrtC x_star *
      (((Real.pi : ℂ) / (((k : ℂ) * q) / 2)) ^ (1 / 2 : ℂ))
    -- Express normPmPoly B t = (J_k)⁻¹ * (I_cen + I_outer)!
    have ht_le : ‖t‖ ≤ R_rad * Real.exp (-64) :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using ht : ‖t‖ ≤ R_w).trans hRw_le_tail
    have houter_bd := gamma_outer_tail_le hm_big B t hRrad_pos hε₁_pos (by linarith) ht_le hRB_norm_bd
    let outer : Set ℝ := Set.Ioo (0 : ℝ) (3 / 4) ∪ Set.Ioi (5 / 4)
    have hW_split : normPmPoly B t =
        (J_k : ℂ)⁻¹ * (∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ),
          Complex.exp ((k : ℂ) * (psiGammaC (x : ℂ) + h_fam t (x : ℂ))) * invSqrtC (x : ℂ)) +
        (J_k : ℂ)⁻¹ * ∫ x in outer,
          ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * matchingPoly B (t / (x : ℂ)) := by
      have hgamma := normPmPoly_eq_gamma_exp (m := m) (by omega) B t
      -- Convert gammaWeight k x * exp(k/2) = exp(k * psiGamma x) * x^{-1/2}!
      have hnorm_fac : (∫ x in Set.Ioi (0 : ℝ), ((gammaWeight k x : ℝ) : ℂ) * matchingPoly B (t / (x : ℂ))) =
          (Real.exp (-((k : ℝ) / 2)) : ℂ) *
            ∫ x in Set.Ioi (0 : ℝ), ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              matchingPoly B (t / (x : ℂ)) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hgw := centered_gammaWeight_eq k hx
        have h1 : gammaWeight k x = Real.exp (-((k : ℝ) / 2)) * (Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ))) := by
          rw [Real.exp_neg, hgw]; field_simp [(Real.exp_pos _).ne']
        rw [h1]; push_cast; ring
      have hZ_eq : (Real.exp (-((k : ℝ) / 2)) : ℝ) * J_k = ∫ x in Set.Ioi (0 : ℝ), gammaWeight k x := by
        dsimp [J_k]; rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hgw := centered_gammaWeight_eq k hx
        rw [Real.exp_neg, hgw]; field_simp [(Real.exp_pos _).ne']
      have hJk_inv_eq : (((∫ x in Set.Ioi (0 : ℝ), gammaWeight k x) : ℝ) : ℂ)⁻¹ *
          ((Real.exp (-((k : ℝ) / 2)) : ℝ) : ℂ) = (J_k : ℂ)⁻¹ := by
        have h1 : (∫ x in Set.Ioi (0 : ℝ), gammaWeight k x)⁻¹ * Real.exp (-((k : ℝ) / 2)) = J_k⁻¹ := by
          rw [← hZ_eq, mul_inv]
          have hne : Real.exp (-((k : ℝ) / 2)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hne, hJk_pos.ne']
        exact_mod_cast h1
      rw [hgamma, hnorm_fac, ← mul_assoc, hJk_inv_eq]
      -- Split Ioi 0 = Icc (3/4) (5/4) ∪ outer!
      have hint_all : IntegrableOn (fun x : ℝ => ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          matchingPoly B (t / (x : ℂ))) (Set.Ioi 0) volume := by
        -- Expand matchingPoly B (t / x) = ∑_{i ≤ m} (t/x)^i * coeff i, each term integrable!
        have hrew : Set.EqOn (fun x : ℝ => ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            matchingPoly B (t / (x : ℂ)))
            (fun x : ℝ => ∑ i ∈ Finset.range (m + 1), (t ^ i * matchingPolyCoeff B i) *
              (((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) : ℝ) : ℂ))) (Set.Ioi 0) := by
          intro x hx
          dsimp only
          rw [matchingPoly_eq_sum_coeff, show 2 * m / 2 = m by omega, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_pow, div_eq_mul_inv, show x ^ (-(i : ℝ)) = (x ^ i)⁻¹ from by
            rw [Real.rpow_neg (Set.mem_Ioi.mp hx).le, Real.rpow_natCast]]
          push_cast; ring
        have hsum_int : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ m) →
            IntegrableOn (fun x : ℝ => ∑ i ∈ s, (t ^ i * matchingPolyCoeff B i) *
              (((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(i : ℝ)) : ℝ) : ℂ)))
              (Set.Ioi 0) volume := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro _; simp only [Finset.sum_empty]; exact MeasureTheory.integrableOn_zero
          | @insert a s ha ihs =>
            intro hall
            have ha_le : a ≤ m := hall a (Finset.mem_insert_self a s)
            have h1 : IntegrableOn (fun x : ℝ => Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(a : ℝ)))
                (Set.Ioi 0) volume :=
              MeasureTheory.IntegrableOn.congr_fun
                ((gamma_inv_moment_eq (m := m) (by omega) ha_le).1.const_mul (Real.exp ((k : ℝ) / 2)))
                (fun x hx => by rw [centered_gammaWeight_eq k (Set.mem_Ioi.mp hx)]; ring) measurableSet_Ioi
            have hterm : IntegrableOn (fun x : ℝ => (t ^ a * matchingPolyCoeff B a) *
                (((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) * x ^ (-(a : ℝ)) : ℝ) : ℂ)))
                (Set.Ioi 0) volume :=
              (Complex.ofRealCLM.integrable_comp h1).const_mul _
            have hrest := ihs (fun i hi => hall i (Finset.mem_insert_of_mem hi))
            have hadd := hterm.add hrest
            refine hadd.congr_fun (fun x _ => by simp [Finset.sum_insert ha]) measurableSet_Ioi
        exact (hsum_int (Finset.range (m + 1)) (fun i hi => by rw [Finset.mem_range] at hi; omega)).congr_fun
          hrew.symm measurableSet_Ioi
      have hunion : Set.Ioi (0 : ℝ) = Set.Icc (3 / 4 : ℝ) (5 / 4) ∪ outer := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Icc, outer, Set.mem_Ioo]
        constructor
        · intro hx0
          by_cases h1 : x < 3 / 4
          · exact Or.inr (Or.inl ⟨hx0, h1⟩)
          · by_cases h2 : x ≤ 5 / 4
            · exact Or.inl ⟨by linarith, h2⟩
            · exact Or.inr (Or.inr (by linarith))
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | h1) <;> linarith
      have hdisj : Disjoint (Set.Icc (3 / 4 : ℝ) (5 / 4)) outer :=
        Set.disjoint_left.mpr fun x h1 h2 => by
          rcases h2 with h | h
          · linarith [h1.1, h.2]
          · simp only [Set.mem_Ioi] at h; linarith [h1.2]
      rw [hunion, MeasureTheory.setIntegral_union hdisj (measurableSet_Ioo.union measurableSet_Ioi)
        (hint_all.mono_set fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])
        (hint_all.mono_set fun x hx => by rcases hx with h | h; exact h.1; simp only [Set.mem_Ioi] at h ⊢; linarith),
        mul_add]
      congr 2
      rw [intervalIntegral.integral_of_le (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have hx0 : 0 < x := by linarith [hx.1]
      have hmem_rad : t / (x : ℂ) ∈ Metric.closedBall (0 : ℂ) R_rad := by
        have h1 : ‖t‖ ≤ R_w := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
        rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le,
          div_le_iff₀ hx0]
        rw [hRrad_eq]
        have h2 : (4 : ℝ) ≤ R_w := (by linarith [Real.add_one_le_exp (65 : ℝ)] : (4 : ℝ) ≤ Real.exp 65).trans hRw_ge
        nlinarith [hx.1]
      rw [psiGammaC_ofReal hx0, invSqrtC_ofReal hx0, mul_add, Complex.exp_add]
      have hk_h : (k : ℂ) * h_fam t (x : ℂ) = logRB (t / (x : ℂ)) := by
        dsimp [h_fam]; field_simp [show (k : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
      rw [hk_h, hlogRB_exp _ hmem_rad, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      push_cast; ring
    -- Bound ‖normPmPoly B t * exp(-k F_star) - 1‖ ≤ 2 / 3!
    -- Set A_pref = invSqrtC x_star * ((π / (k q / 2))^{1/2}) / J_k!
    let A_pref : ℂ := (J_k : ℂ)⁻¹ * (invSqrtC x_star * (((Real.pi : ℂ) / (((k : ℂ) * q) / 2)) ^ (1 / 2 : ℂ)))
    have hmain_fac : (J_k : ℂ)⁻¹ * main_val = Complex.exp ((k : ℂ) * F_star) * A_pref := by
      dsimp [main_val, A_pref]; ring
    -- Show ‖A_pref - 1‖ ≤ 1 / 3!
    have hA_near : ‖A_pref - 1‖ ≤ 2 / 5 := by
      -- A_pref = invSqrtC x_star * ((1 / (2 q))^{1/2}) * (√(4π / k) / J_k)!
      have hsplit_cpow : (((Real.pi : ℂ) / (((k : ℂ) * q) / 2)) ^ (1 / 2 : ℂ)) =
          ((Real.sqrt (4 * Real.pi / (k : ℝ)) : ℝ) : ℂ) * (((2 : ℂ) * q)⁻¹ ^ (1 / 2 : ℂ)) := by
        have hq_re : 49 / 100 ≤ q.re := by
          have h1 := Complex.abs_re_le_norm (q - 1 / 2)
          have h2 : (q - 1 / 2 : ℂ).re = q.re - 1 / 2 := by simp
          rw [h2] at h1; linarith [(abs_le.mp (h1.trans hq_near)).1]
        have h2q_re : 0 < ((2 : ℂ) * q)⁻¹.re := by
          rw [Complex.inv_re]
          have h1 : ((2 : ℂ) * q).re = 2 * q.re := by simp
          have h2 : 0 < Complex.normSq ((2 : ℂ) * q) := Complex.normSq_pos.mpr (fun h0 => by
            rw [h0, Complex.zero_re] at h1; linarith)
          exact div_pos (by linarith) h2
        have harg : (Real.pi : ℂ) / (((k : ℂ) * q) / 2) =
            ((4 * Real.pi / (k : ℝ) : ℝ) : ℂ) * ((2 : ℂ) * q)⁻¹ := by
          have hq_ne : q ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hq_re; linarith
          push_cast; field_simp [hk_pos.ne', hq_ne]; ring
        rw [harg, Complex.ofReal_mul_cpow (by positivity), Real.sqrt_eq_rpow,
          Complex.ofReal_cpow (by positivity)]
        norm_num
      have hA_prod : A_pref = invSqrtC x_star * (((2 : ℂ) * q)⁻¹ ^ (1 / 2 : ℂ)) *
          (((Real.sqrt (4 * Real.pi / (k : ℝ)) / J_k : ℝ) : ℂ)) := by
        dsimp [A_pref]; rw [hsplit_cpow]; push_cast; ring
      -- Bound each of the 3 factors close to 1!
      have hf1 : ‖invSqrtC x_star - 1‖ ≤ 1 / 50 := by
        rw [invSqrtC]
        have hlog : ‖Complex.log x_star‖ ≤ 2 * (9 * ε₁) := by
          set u := x_star - 1
          have hx_eq : x_star = 1 + u := by dsimp [u]; ring
          have hu_le : ‖u‖ ≤ 9 * ε₁ := hx_dist
          rw [hx_eq]
          have hlog_int : Complex.log (1 + u) = ∫ s in (0 : ℝ)..1, u / (1 + (s : ℂ) * u) := by
            have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
                HasDerivAt (fun t : ℝ => Complex.log (1 + (t : ℂ) * u)) (u / (1 + (s : ℂ) * u)) s := fun s hs => by
              have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
              have hslit : 1 + (s : ℂ) * u ∈ Complex.slitPlane := by
                rw [Complex.mem_slitPlane_iff]; left
                have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 4 := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1]
                  nlinarith [norm_nonneg u, hs'.1, hs'.2, hu_le, hε₁_le2]
                have hre := Complex.abs_re_le_norm ((s : ℂ) * u)
                simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp (hre.trans h1)).1]
              have hlin : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * u) u s := by
                have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * u) u s := by
                  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
                    (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const u
                exact h0.const_add (1 : ℂ)
              exact ((Complex.hasDerivAt_log hslit).comp s hlin).congr_deriv (by rw [mul_comm, ← div_eq_mul_inv])
            have hcont : ContinuousOn (fun s : ℝ => u / (1 + (s : ℂ) * u)) (Set.Icc 0 1) := by
              refine continuousOn_const.div (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
              intro s hs h0
              have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 4 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
                nlinarith [norm_nonneg u, hs.1, hs.2, hu_le, hε₁_le2]
              have h2 : 3 / 4 ≤ ‖1 + (s : ℂ) * u‖ := by
                have := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
                rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
              rw [h0, norm_zero] at h2; linarith
            simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              (hcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable).symm
          rw [hlog_int]
          have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖u / (1 + (s : ℂ) * u)‖ ≤ 2 * (9 * ε₁) := fun s hs => by
            have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
            have h1 : ‖(s : ℂ) * u‖ ≤ 1 / 4 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1.le]
              nlinarith [norm_nonneg u, hs'.1, hs'.2, hu_le, hε₁_le2]
            have h2 : 1 / 2 ≤ ‖1 + (s : ℂ) * u‖ := by
              have := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
              rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
            rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [hu_le, hε₁_pos]
          simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2 * (9 * ε₁)) hpt
        have harg : ‖-(1 / 2 : ℂ) * Complex.log x_star‖ ≤ 9 * ε₁ := by
          rw [norm_mul, norm_neg]; have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [hhalf]; linarith
        exact (norm_cexp_sub_one_le (harg.trans (by linarith))).trans (by linarith)
      have hf2 : ‖((2 : ℂ) * q)⁻¹ ^ (1 / 2 : ℂ) - 1‖ ≤ 1 / 20 := by
        have h2q_near : ‖((2 : ℂ) * q)⁻¹ - 1‖ ≤ 1 / 20 := by
          have h2q_1 : ‖(2 : ℂ) * q - 1‖ ≤ 200 * ε₁ := by
            have : (2 : ℂ) * q - 1 = 2 * (q - 1 / 2) := by ring
            rw [this, norm_mul]; norm_num; linarith
          have h2q_lo : 1 / 2 ≤ ‖(2 : ℂ) * q‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((2 : ℂ) * q)
            rw [norm_one, norm_sub_rev] at this; linarith
          have h2q_ne : (2 : ℂ) * q ≠ 0 := fun h0 => by rw [h0, norm_zero] at h2q_lo; linarith
          have hrew : ((2 : ℂ) * q)⁻¹ - 1 = -((2 : ℂ) * q - 1) / ((2 : ℂ) * q) := by
            rw [sub_eq_iff_eq_add, div_add_one h2q_ne]; field_simp [h2q_ne]; ring
          rw [hrew, norm_div, norm_neg, div_le_iff₀ (by linarith)]; linarith
        exact (norm_cpow_half_sub_one_le (h2q_near.trans (by norm_num))).trans h2q_near
      have hf3 : ‖(((Real.sqrt (4 * Real.pi / (k : ℝ)) / J_k : ℝ) : ℂ)) - 1‖ ≤ 1 / 4 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hS_pos : 0 < Real.sqrt (4 * Real.pi / (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have hJk_abs := abs_le.mp hJk_asymp
        have hJk_ge : (4 / 5 : ℝ) * Real.sqrt (4 * Real.pi / (k : ℝ)) ≤ J_k := by linarith
        rw [show Real.sqrt (4 * Real.pi / (k : ℝ)) / J_k - 1 = (Real.sqrt (4 * Real.pi / (k : ℝ)) - J_k) / J_k by
          field_simp [hJk_pos.ne']]
        rw [abs_div, abs_of_pos hJk_pos, div_le_iff₀ hJk_pos, abs_sub_comm]
        linarith
      -- Product of 3 factors within 1/50, 1/20, 1/4 of 1 is within 1/3 of 1!
      rw [hA_prod]
      set a := invSqrtC x_star
      set b := ((2 : ℂ) * q)⁻¹ ^ (1 / 2 : ℂ)
      set c := ((Real.sqrt (4 * Real.pi / (k : ℝ)) / J_k : ℝ) : ℂ)
      have ha_le : ‖a‖ ≤ 51 / 50 := by
        have := norm_add_le (a - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
      have hb_le : ‖b‖ ≤ 21 / 20 := by
        have := norm_add_le (b - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
      have hdecomp : a * b * c - 1 = a * b * (c - 1) + a * (b - 1) + (a - 1) := by ring
      rw [hdecomp]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_mul, norm_mul, norm_mul]
      have h1 : ‖a‖ * ‖b‖ * ‖c - 1‖ ≤ (51 / 50) * (21 / 20) * (1 / 4) := by gcongr
      have h2 : ‖a‖ * ‖b - 1‖ ≤ (51 / 50) * (1 / 20) := by gcongr
      linarith
    have hA_le : ‖A_pref‖ ≤ 7 / 5 := by
      have := norm_add_le (A_pref - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
    -- Now combine hW_split, hcen_bd, houter_bd, hA_near!
    have hW_err : normPmPoly B t * Complex.exp (-((k : ℂ) * F_star)) - 1 =
        (A_pref - 1) +
        (J_k : ℂ)⁻¹ * ((∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ),
          Complex.exp ((k : ℂ) * (psiGammaC (x : ℂ) + h_fam t (x : ℂ))) * invSqrtC (x : ℂ)) - main_val) *
          Complex.exp (-((k : ℂ) * F_star)) +
        ((J_k : ℂ)⁻¹ * ∫ x in outer,
          ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * matchingPoly B (t / (x : ℂ))) *
          Complex.exp (-((k : ℂ) * F_star)) := by
      rw [hW_split, add_mul]
      have h1 : (J_k : ℂ)⁻¹ * main_val * Complex.exp (-((k : ℂ) * F_star)) = A_pref := by
        rw [hmain_fac, mul_comm (Complex.exp _) A_pref, mul_assoc, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, mul_one]
      have h2 : (J_k : ℂ)⁻¹ * ((∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ),
          Complex.exp ((k : ℂ) * (psiGammaC (x : ℂ) + h_fam t (x : ℂ))) * invSqrtC (x : ℂ)) - main_val) *
          Complex.exp (-((k : ℂ) * F_star)) =
          (J_k : ℂ)⁻¹ * (∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ),
            Complex.exp ((k : ℂ) * (psiGammaC (x : ℂ) + h_fam t (x : ℂ))) * invSqrtC (x : ℂ)) *
            Complex.exp (-((k : ℂ) * F_star)) -
          (J_k : ℂ)⁻¹ * main_val * Complex.exp (-((k : ℂ) * F_star)) := by ring
      rw [h2, h1]; ring
    have hterm2 : ‖(J_k : ℂ)⁻¹ * ((∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ),
        Complex.exp ((k : ℂ) * (psiGammaC (x : ℂ) + h_fam t (x : ℂ))) * invSqrtC (x : ℂ)) - main_val) *
        Complex.exp (-((k : ℂ) * F_star))‖ ≤ (1 / 10 : ℝ) * (7 / 5) := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hJk_pos.le]
      have hnorm_main : J_k⁻¹ * ‖main_val‖ * ‖Complex.exp (-((k : ℂ) * F_star))‖ = ‖A_pref‖ := by
        have h1 : (J_k : ℂ)⁻¹ * main_val * Complex.exp (-((k : ℂ) * F_star)) = A_pref := by
          rw [hmain_fac, mul_comm (Complex.exp _) A_pref, mul_assoc, ← Complex.exp_add, add_neg_cancel,
            Complex.exp_zero, mul_one]
        have h2 := congrArg norm h1
        simpa [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hJk_pos.le] using h2
      calc J_k⁻¹ * ‖(∫ x in (3 / 4 : ℝ)..(5 / 4 : ℝ), _) - main_val‖ * ‖Complex.exp (-((k : ℂ) * F_star))‖
          ≤ J_k⁻¹ * ((1 / 10 : ℝ) * ‖main_val‖) * ‖Complex.exp (-((k : ℂ) * F_star))‖ := by gcongr
        _ = (1 / 10 : ℝ) * (J_k⁻¹ * ‖main_val‖ * ‖Complex.exp (-((k : ℂ) * F_star))‖) := by ring
        _ = (1 / 10 : ℝ) * ‖A_pref‖ := by rw [hnorm_main]
        _ ≤ (1 / 10 : ℝ) * (7 / 5) := by gcongr
    have hterm3 : ‖((J_k : ℂ)⁻¹ * ∫ x in outer,
        ((Real.exp ((k : ℝ) * psiGamma x) * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * matchingPoly B (t / (x : ℂ))) *
        Complex.exp (-((k : ℂ) * F_star))‖ ≤ 1 / 10 := by
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((k : ℂ) * F_star)).re ≤ 2 * ε₁ * (k : ℝ) := by
        have h1 : (-((k : ℂ) * F_star)).re = -(k : ℝ) * (F_star).re := by simp
        rw [h1]
        have h2 := Complex.abs_re_le_norm F_star
        nlinarith [(abs_le.mp (h2.trans hF_bd)).1]
      calc _ ≤ Real.exp (-((k : ℝ) / 500)) * Real.exp (2 * ε₁ * (k : ℝ)) :=
            mul_le_mul houter_bd (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * ε₁ * (k : ℝ) - (k : ℝ) / 500) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by nlinarith [hk_big_R, hε₁_le2])
        _ ≤ 1 / 10 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 4
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h3
            norm_num at h3; linarith
    refine ⟨x_star, hx_mem, hx_fix, hx_dist, hF_bd, ?_⟩
    rw [show normPmPoly B t * Complex.exp (-((k : ℂ) * (psiGammaC x_star + h_fam t x_star))) - 1 = _ from hW_err]
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))
  -- Step 1: normPmPoly B t ≠ 0 on closedBall 0 R_w!
  have hW_ne : ∀ t ∈ Metric.closedBall (0 : ℂ) R_w, normPmPoly B t ≠ 0 := by
    intro t ht h0
    obtain ⟨x_star, _, _, _, _, hrat⟩ := hsaddle_all t ht
    rw [h0, zero_mul, zero_sub, norm_neg, norm_one] at hrat
    linarith
  have hW_diff : Differentiable ℂ (normPmPoly B) := by unfold normPmPoly; fun_prop
  have hW0 : normPmPoly B 0 = 1 := by
    rw [normPmPoly_eq_sum_invGammaCoeff]
    rw [Finset.sum_eq_single 0]
    · have hcoeff0 : matchingPolyCoeff B 0 = 1 := by
        unfold matchingPolyCoeff
        have h1 : (Finset.univ : Finset (Finset (Sym2 (Fin k)))).filter (fun S => IsMatching S ∧ S.card = 0) = {∅} := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ ⟨by simp, by simp⟩, h⟩⟩
        rw [h1, Finset.sum_singleton]; simp
      simp [invGammaCoeff, hcoeff0]
    · intro i _ hi0; simp [zero_pow hi0]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos _))).elim
  have ⟨hlogW0, hlogW_exp, hlogW_diff, hlogW_uniq⟩ :=
    radial_log_spec (normPmPoly B) hW_diff hW0 hRw_pos hW_ne
  refine ⟨hW_ne, hlogW0, hlogW_exp, hlogW_diff, fun t ht => ?_⟩
  -- Step 2: Match logWB t along the radial ray u ↦ u * t with G_ray(u) = k * F(x_*(u t)) + log(W_B(u t) e^{-k F(x_*(u t))})!
  have hut_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1, (u : ℂ) * t ∈ Metric.closedBall (0 : ℂ) R_w := fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    have ht_le : ‖t‖ ≤ R_w := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
    nlinarith [hu.1, hu.2, ht_le, norm_nonneg t]
  let x_ray : ℝ → ℂ := fun u =>
    if hu : u ∈ Set.Icc (0 : ℝ) 1 then
      (hsaddle_all ((u : ℂ) * t) (hut_ball u hu)).choose
    else 1
  have hx_ray_spec : ∀ u (hu : u ∈ Set.Icc (0 : ℝ) 1),
      x_ray u ∈ Metric.closedBall (1 : ℂ) (1 / 8) ∧
      x_ray u = 1 + 2 * x_ray u * deriv (h_fam ((u : ℂ) * t)) (x_ray u) ∧
      ‖x_ray u - 1‖ ≤ 9 * ε₁ ∧
      ‖psiGammaC (x_ray u) + h_fam ((u : ℂ) * t) (x_ray u)‖ ≤ 2 * ε₁ ∧
      ‖normPmPoly B ((u : ℂ) * t) * Complex.exp (-((k : ℂ) * (psiGammaC (x_ray u) + h_fam ((u : ℂ) * t) (x_ray u)))) - 1‖ ≤ 2 / 3 :=
    fun u hu => by
      dsimp only [x_ray]; simp only [hu, ↓reduceDIte]
      exact (hsaddle_all ((u : ℂ) * t) (hut_ball u hu)).choose_spec
  -- Continuity of u ↦ x_ray u on [0, 1] via 1/2-contraction!
  have hx_ray_cont : ContinuousOn x_ray (Set.Icc 0 1) := by
    intro u₀ hu₀
    rw [Metric.continuousWithinAt_iff]
    intro δ₀ hδ₀
    -- At fixed x₀ = x_ray u₀, u ↦ 2 * x₀ * deriv (h_fam (u t)) x₀ is continuous!
    have hdh_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (1 : ℂ) (1 / 8),
        deriv (h_fam ((u : ℂ) * t)) x = -(((k : ℂ)⁻¹) * deriv logRB (((u : ℂ) * t) / x) * (((u : ℂ) * t) / x ^ 2)) := by
      intro u hu x hx
      have hx_ne : x ≠ 0 := by
        have h1 : ‖x - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at h1; linarith
      have hut_mem : ((u : ℂ) * t) / x ∈ Metric.ball (0 : ℂ) R_rad := by
        have ht_le : ‖t‖ ≤ R_w := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
        have hx_lo : 7 / 8 ≤ ‖x‖ := by
          have h1 : ‖x - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          have h2 := norm_sub_norm_le (1 : ℂ) x; rw [norm_one, norm_sub_rev] at h2; linarith
        rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1,
          div_lt_iff₀ (by linarith), hRrad_eq]
        have h4 : (4 : ℝ) < R_w := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (65 : ℝ)]) hRw_ge
        nlinarith [hu.1, hu.2, ht_le, hx_lo, norm_nonneg t]
      have hd1 : HasDerivAt (fun w : ℂ => ((u : ℂ) * t) / w) (-(((u : ℂ) * t) / x ^ 2)) x := by
        have hinv := hasDerivAt_inv hx_ne
        exact (hinv.const_mul ((u : ℂ) * t)).congr_deriv (by field_simp [hx_ne])
      have hd2 : HasDerivAt logRB (deriv logRB (((u : ℂ) * t) / x)) (((u : ℂ) * t) / x) :=
        (hlogRB_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hut_mem)).hasDerivAt
      have hd3 := (hd2.comp x hd1).const_mul ((k : ℂ)⁻¹)
      exact hd3.deriv.trans (by ring)
    have hcont_at_x0 : ContinuousWithinAt (fun u : ℝ => 1 + 2 * x_ray u₀ * deriv (h_fam ((u : ℂ) * t)) (x_ray u₀))
        (Set.Icc 0 1) u₀ := by
      have hcongr : Set.EqOn (fun u : ℝ => 1 + 2 * x_ray u₀ * deriv (h_fam ((u : ℂ) * t)) (x_ray u₀))
          (fun u : ℝ => 1 + 2 * x_ray u₀ * (-(((k : ℂ)⁻¹) * deriv logRB (((u : ℂ) * t) / x_ray u₀) *
            (((u : ℂ) * t) / (x_ray u₀) ^ 2)))) (Set.Icc 0 1) :=
        fun u hu => by dsimp only; rw [hdh_eq u hu (x_ray u₀) (hx_ray_spec u₀ hu₀).1]
      refine ContinuousWithinAt.congr ?_ hcongr (hcongr hu₀)
      have hdl_diff : DifferentiableOn ℂ (deriv logRB) (Metric.ball (0 : ℂ) R_rad) :=
        hlogRB_diff.deriv Metric.isOpen_ball
      have hx0_mem : x_ray u₀ ∈ Metric.closedBall (1 : ℂ) (1 / 8) := (hx_ray_spec u₀ hu₀).1
      have hut0_mem : ((u₀ : ℂ) * t) / x_ray u₀ ∈ Metric.ball (0 : ℂ) R_rad := by
        have ht_le : ‖t‖ ≤ R_w := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
        have hx_lo : 7 / 8 ≤ ‖x_ray u₀‖ := by
          have h1 : ‖x_ray u₀ - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx0_mem
          have h2 := norm_sub_norm_le (1 : ℂ) (x_ray u₀); rw [norm_one, norm_sub_rev] at h2; linarith
        rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu₀.1,
          div_lt_iff₀ (by linarith), hRrad_eq]
        have h4 : (4 : ℝ) < R_w := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (65 : ℝ)]) hRw_ge
        nlinarith [hu₀.1, hu₀.2, ht_le, hx_lo, norm_nonneg t]
      let q_lin : ℝ → ℂ := fun u => ((u : ℂ) * t) / x_ray u₀
      have hql_c : ContinuousAt q_lin u₀ := ((Complex.continuous_ofReal.mul continuous_const).div_const _).continuousAt
      have hc1 : ContinuousAt (fun u : ℝ => deriv logRB (q_lin u)) u₀ :=
        ContinuousAt.comp (g := deriv logRB) (f := q_lin)
          (hdl_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hut0_mem)).continuousAt hql_c
      have hc2 : ContinuousAt (fun u : ℝ => ((u : ℂ) * t) / (x_ray u₀) ^ 2) u₀ :=
        ((Complex.continuous_ofReal.mul continuous_const).div_const _).continuousAt
      exact (continuousAt_const.add (continuousAt_const.mul ((continuousAt_const.mul hc1).mul hc2).neg)).continuousWithinAt
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousWithinAt_iff.mp hcont_at_x0 (δ₀ / 2) (by positivity)
    refine ⟨η₁, hη₁_pos, fun u hu hdu => ?_⟩
    -- 1/2-contraction of T_u on closedBall 1 (1/8) gives ‖x_ray u - x_ray u₀‖ ≤ 2 ‖T_u(x_ray u₀) - T_{u₀}(x_ray u₀)‖!
    have hut_cl : (u : ℂ) * t ∈ Metric.closedBall (0 : ℂ) R_w := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      have ht_le : ‖t‖ ≤ R_w := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
      nlinarith [hu.1, hu.2, ht_le, norm_nonneg t]
    have ⟨hdiff_u, hbd_u⟩ := hh_fam_prop ((u : ℂ) * t) hut_cl
    have hcb_u := cauchy_deriv_bounds_ball1 hε₁_pos.le hdiff_u hbd_u
    let Tu : ℂ → ℂ := fun x => 1 + 2 * x * deriv (h_fam ((u : ℂ) * t)) x
    have hTu_lip : ‖Tu (x_ray u) - Tu (x_ray u₀)‖ ≤ (1 / 2 : ℝ) * ‖x_ray u - x_ray u₀‖ := by
      have hconv : Convex ℝ (Metric.closedBall (1 : ℂ) (1 / 8)) := convex_closedBall 1 (1 / 8)
      have hTu_diff : DifferentiableOn ℂ Tu (Metric.ball (1 : ℂ) (3 / 4)) :=
        (differentiableOn_const 1).add (((differentiableOn_const 2).mul differentiableOn_id).mul (hdiff_u.deriv Metric.isOpen_ball))
      have hsub_ball : Metric.closedBall (1 : ℂ) (1 / 8) ⊆ Metric.ball (1 : ℂ) (3 / 4) :=
        Metric.closedBall_subset_ball (by norm_num)
      refine hconv.norm_image_sub_le_of_norm_deriv_le
        (fun w hw => hTu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub_ball hw)))
        (fun w hw => ?_) (hx_ray_spec u₀ hu₀).1 (hx_ray_spec u hu).1
      have hd1 : HasDerivAt (deriv (h_fam ((u : ℂ) * t))) (iteratedDeriv 2 (h_fam ((u : ℂ) * t)) w) w := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hdiff_u.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (hsub_ball hw))).hasDerivAt
      have hdT : HasDerivAt Tu (2 * deriv (h_fam ((u : ℂ) * t)) w + 2 * w * iteratedDeriv 2 (h_fam ((u : ℂ) * t)) w) w := by
        have hm : HasDerivAt (fun x : ℂ => 2 * x) 2 w :=
          ((hasDerivAt_id w).const_mul (2 : ℂ)).congr_deriv (mul_one _)
        exact ((hasDerivAt_const w (1 : ℂ)).add (hm.mul hd1)).congr_deriv (by ring)
      rw [hdT.deriv]
      have hwn : ‖w‖ ≤ 9 / 8 := by
        have h1 : ‖w - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have := norm_add_le (w - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
      have ⟨hd_bd, hd2_bd, _⟩ := hcb_u w (Metric.closedBall_subset_closedBall (by norm_num) hw)
      calc ‖2 * deriv (h_fam ((u : ℂ) * t)) w + 2 * w * iteratedDeriv 2 (h_fam ((u : ℂ) * t)) w‖
          ≤ 2 * ‖deriv (h_fam ((u : ℂ) * t)) w‖ + 2 * ‖w‖ * ‖iteratedDeriv 2 (h_fam ((u : ℂ) * t)) w‖ := by
            refine (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_mul]; norm_num)
        _ ≤ 2 * (4 * ε₁) + 2 * (9 / 8) * (32 * ε₁) := by gcongr
        _ ≤ 1 / 2 := by linarith
    have hstep := hη₁ hu hdu
    rw [dist_eq_norm] at hstep ⊢
    have hfix_u := (hx_ray_spec u hu).2.1
    have hfix_u0 := (hx_ray_spec u₀ hu₀).2.1
    have htri : ‖x_ray u - x_ray u₀‖ ≤ ‖Tu (x_ray u) - Tu (x_ray u₀)‖ + ‖Tu (x_ray u₀) - x_ray u₀‖ := by
      calc ‖x_ray u - x_ray u₀‖ = ‖(Tu (x_ray u) - Tu (x_ray u₀)) + (Tu (x_ray u₀) - x_ray u₀)‖ := by
            congr 1; dsimp [Tu]; linear_combination hfix_u
        _ ≤ _ := norm_add_le _ _
    have hdiff_u0 : ‖Tu (x_ray u₀) - x_ray u₀‖ < δ₀ / 2 := by
      simpa only [Tu, ← hfix_u0] using hstep
    linarith
  -- Construct continuous logarithm M_ray along [0, 1] and identify logWB t = M_ray 1!
  let M_ray : ℝ → ℂ := fun u =>
    (k : ℂ) * (psiGammaC (x_ray u) + h_fam ((u : ℂ) * t) (x_ray u)) +
    Complex.log (normPmPoly B ((u : ℂ) * t) *
      Complex.exp (-((k : ℂ) * (psiGammaC (x_ray u) + h_fam ((u : ℂ) * t) (x_ray u)))))
  have hM_cont : ContinuousOn M_ray (Set.Icc 0 1) := by
    have hF_ray_cont : ContinuousOn (fun u : ℝ => psiGammaC (x_ray u) + h_fam ((u : ℂ) * t) (x_ray u)) (Set.Icc 0 1) := by
      refine ContinuousOn.add ?_ ?_
      · intro u hu
        have hre : 0 < (x_ray u).re := re_pos_of_mem_ball_one (r := 1 / 4) (by norm_num)
          (Metric.closedBall_subset_ball (by norm_num) (hx_ray_spec u hu).1)
        exact (hasDerivAt_psiGammaC hre).continuousAt.comp_continuousWithinAt (hx_ray_cont u hu)
      · intro u hu
        have hx_ne : x_ray u ≠ 0 := by
          have h1 : ‖x_ray u - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hx_ray_spec u hu).1
          intro h0; rw [h0, zero_sub, norm_neg, norm_one] at h1; linarith
        have hut_mem : ((u : ℂ) * t) / x_ray u ∈ Metric.ball (0 : ℂ) R_rad := by
          have ht_le : ‖t‖ ≤ R_w := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
          have hx_lo : 7 / 8 ≤ ‖x_ray u‖ := by
            have h1 : ‖x_ray u - 1‖ ≤ 1 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hx_ray_spec u hu).1
            have h2 := norm_sub_norm_le (1 : ℂ) (x_ray u); rw [norm_one, norm_sub_rev] at h2; linarith
          rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1,
            div_lt_iff₀ (by linarith), hRrad_eq]
          have h4 : (4 : ℝ) < R_w := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (65 : ℝ)]) hRw_ge
          nlinarith [hu.1, hu.2, ht_le, hx_lo, norm_nonneg t]
        let q_div : ℝ → ℂ := fun v => ((v : ℂ) * t) / x_ray v
        have hc_div : ContinuousWithinAt q_div (Set.Icc 0 1) u :=
          ((Complex.continuous_ofReal.continuousWithinAt.mul continuousWithinAt_const).div (hx_ray_cont u hu) hx_ne)
        exact continuousWithinAt_const.mul
          (ContinuousAt.comp_continuousWithinAt (g := logRB) (f := q_div)
            (hlogRB_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hut_mem)).continuousAt hc_div)
    refine (continuousOn_const.mul hF_ray_cont).add ?_
    intro u hu
    have hrat_bd := (hx_ray_spec u hu).2.2.2.2
    let arg_ray : ℝ → ℂ := fun v => normPmPoly B ((v : ℂ) * t) *
      Complex.exp (-((k : ℂ) * (psiGammaC (x_ray v) + h_fam ((v : ℂ) * t) (x_ray v))))
    have hslit : arg_ray u ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have hre := Complex.abs_re_le_norm (arg_ray u - 1)
      simp only [Complex.sub_re, Complex.one_re] at hre
      linarith [(abs_le.mp (hre.trans hrat_bd)).1]
    have hc_arg : ContinuousWithinAt arg_ray (Set.Icc 0 1) u :=
      (hW_diff.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt.mul
        ((continuousWithinAt_const.mul (hF_ray_cont u hu)).neg.cexp)
    exact (Complex.hasDerivAt_log hslit).continuousAt.comp_continuousWithinAt hc_arg
  have hM0 : M_ray 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ⟨hx0_mem, hx0_fix, _, _, _⟩ := hx_ray_spec 0 h0_mem
    have hfam0 : h_fam ((0 : ℝ) * t) = fun _ => 0 := funext fun x => by
      simp [h_fam, hlogRB0]
    have hderiv0 : deriv (h_fam ((0 : ℝ) * t)) (x_ray 0) = 0 := by rw [hfam0]; simp [deriv_const]
    have hx0_one : x_ray 0 = 1 := by rw [hderiv0, mul_zero, add_zero] at hx0_fix; exact hx0_fix
    dsimp [M_ray]
    rw [zero_mul, hx0_one, hW0]
    have h0 : h_fam 0 1 = 0 := by simp [h_fam, hlogRB0]
    simp [psiGammaC, h0]
  have hM_exp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp (M_ray u) = normPmPoly B ((u : ℂ) * t) := by
    intro u hu
    dsimp [M_ray]
    rw [Complex.exp_add]
    have hrat_bd := (hx_ray_spec u hu).2.2.2.2
    have hne_arg : normPmPoly B ((u : ℂ) * t) *
        Complex.exp (-((k : ℂ) * (psiGammaC (x_ray u) + h_fam ((u : ℂ) * t) (x_ray u)))) ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hrat_bd; linarith
    rw [Complex.exp_log hne_arg, mul_comm (normPmPoly B _), ← mul_assoc, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_mul]
  have hlog_eq : logWB t = M_ray 1 := hlogW_uniq t ht M_ray hM_cont hM0 hM_exp
  rw [hlog_eq]
  -- Bound ‖M_ray 1‖ ≤ 2 * ε₁ * k + 3 ≤ ε * k!
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ⟨_, _, _, hF1_bd, hrat1_bd⟩ := hx_ray_spec 1 h1_mem
  have hlog_23 : ∀ w : ℂ, ‖w - 1‖ ≤ 2 / 3 → ‖Complex.log w‖ ≤ 2 := by
    intro w hw
    set u := w - 1
    have hw_eq : w = 1 + u := by dsimp [u]; ring
    rw [hw_eq]
    have hlog_int : Complex.log (1 + u) = ∫ s in (0 : ℝ)..1, u / (1 + (s : ℂ) * u) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun v : ℝ => Complex.log (1 + (v : ℂ) * u)) (u / (1 + (s : ℂ) * u)) s := fun s hs => by
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
        have hslit : 1 + (s : ℂ) * u ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          have h1 : ‖(s : ℂ) * u‖ ≤ 2 / 3 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1]; nlinarith [hs'.1, hs'.2, hw, norm_nonneg u]
          have hre := Complex.abs_re_le_norm ((s : ℂ) * u)
          simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp (hre.trans h1)).1]
        have hlin : HasDerivAt (fun v : ℝ => 1 + (v : ℂ) * u) u s := by
          have h0 : HasDerivAt (fun v : ℝ => (v : ℂ) * u) u s := by
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
              (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const u
          exact h0.const_add (1 : ℂ)
        exact ((Complex.hasDerivAt_log hslit).comp s hlin).congr_deriv (by rw [mul_comm, ← div_eq_mul_inv])
      have hcont : ContinuousOn (fun s : ℝ => u / (1 + (s : ℂ) * u)) (Set.Icc 0 1) := by
        refine continuousOn_const.div (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) ?_
        intro s hs h0
        have h1 : ‖(s : ℂ) * u‖ ≤ 2 / 3 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.1, hs.2, hw, norm_nonneg u]
        have h2 : 1 / 3 ≤ ‖1 + (s : ℂ) * u‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
          rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
        rw [h0, norm_zero] at h2; linarith
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable).symm
    rw [hlog_int]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖u / (1 + (s : ℂ) * u)‖ ≤ 2 := fun s hs => by
      have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
      have h1 : ‖(s : ℂ) * u‖ ≤ 2 / 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1.le]; nlinarith [hs'.1, hs'.2, hw, norm_nonneg u]
      have h2 : 1 / 3 ≤ ‖1 + (s : ℂ) * u‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-((s : ℂ) * u))
        rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
      rw [norm_div, div_le_iff₀ (by linarith)]; linarith
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2) hpt
  have h2_le : (2 : ℝ) ≤ (ε / 2) * (k : ℝ) := by
    have hN_lin : (16 / ε : ℝ) ≤ (N : ℝ) := by
      have h1 : N_lin ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have h2 : (16 / ε : ℝ) ≤ (N_lin : ℝ) := by dsimp [N_lin]; push_cast; linarith [Nat.le_ceil (16 / ε)]
      exact h2.trans (by exact_mod_cast h1)
    have h1 : (16 : ℝ) ≤ ε * (N : ℝ) := by linarith [(div_le_iff₀ hε).mp hN_lin]
    dsimp [k]; nlinarith
  dsimp [M_ray]
  simp only [Complex.ofReal_one] at hF1_bd hrat1_bd ⊢
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  have hpartA : (k : ℝ) * ‖psiGammaC (x_ray 1) + h_fam (1 * t) (x_ray 1)‖ ≤ (k : ℝ) * (2 * ε₁) :=
    mul_le_mul_of_nonneg_left hF1_bd hk_pos.le
  have hpartB := hlog_23 _ hrat1_bd
  dsimp [k] at hpartA h2_le ⊢
  nlinarith

/-- **Cauchy Taylor Truncation of `log W_B(1)` (`paper.tex` equation `eq:WB-truncation`, line 537)**:
    For any fixed `L : ℕ` with `L ≥ ⌈5 / (κ * η)⌉₊`, under the hypotheses of Theorem 3.2,
    the Taylor polynomial of `logWB` of degree `L` at `0` approximates `logWB 1` to error `≤ N^{-4}`:
    `‖logWB 1 - ∑ i ∈ Finset.range (L + 1), iteratedDeriv i logWB 0 / i!‖ ≤ (N : ℝ)⁻¹ ^ 4`. -/
theorem theorem_3_2_cauchy_truncation
    {κ C₀ η : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1 / 2) (hC₀ : 0 < C₀)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1 / 100000)
    (hη_le2 : η ≤ 1 / (100 * (Nat.ceil (4 / κ) : ℝ)))
    {L : ℕ} (hL : Nat.ceil (5 / (κ * η)) ≤ L) :
    ∃ N₀ : ℕ, ∀ (N m : ℕ) (r H : ℝ) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
      N₀ ≤ N → (N : ℝ) / 2 ≤ ((2 * m : ℕ) : ℝ) → ((2 * m : ℕ) : ℝ) ≤ 2 * (N : ℝ) →
      (N : ℝ) ^ κ ≤ r → r ≤ Real.sqrt (N : ℝ) → 0 ≤ H → H ≤ Real.sqrt (N : ℝ) →
      IsComplexZeroFreeMat B r H C₀ →
      let logWB : ℂ → ℂ := fun t =>
        ∫ s in (0 : ℝ)..1, (deriv (normPmPoly B) ((s : ℂ) * t) * t) / normPmPoly B ((s : ℂ) * t)
      ‖logWB 1 - ∑ i ∈ Finset.range (L + 1), iteratedDeriv i logWB 0 / (i.factorial : ℂ)‖ ≤
        ((N : ℝ)⁻¹) ^ 4 := by
  obtain ⟨N₁, hpart3⟩ := theorem_3_2_part_iii hκ_pos hκ_le hC₀ hη_pos hη_le1 hη_le2 (1 / 16) (by norm_num)
  let N_rad : ℕ := Nat.ceil (((2 : ℝ) ^ (L + 2)) ^ (1 / (κ * η))) + 1
  let N₀ : ℕ := max N₁ (max N_rad 4)
  refine ⟨N₀, fun N m r H B hN hk_lo hk_hi hr_lo hr_hi hH_nn hH_hi hB => ?_⟩
  intro logWB
  let k : ℕ := 2 * m
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by
    have : 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos κ) hr_lo
  set R_w : ℝ := r ^ η
  have hRw_ge_pow : (2 : ℝ) ^ (L + 2) ≤ R_w := by
    have hN_rad : ((2 : ℝ) ^ (L + 2)) ^ (1 / (κ * η)) ≤ (N : ℝ) := by
      have h1 : N_rad ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have h2 : ((2 : ℝ) ^ (L + 2)) ^ (1 / (κ * η)) ≤ (N_rad : ℝ) := by
        dsimp [N_rad]; push_cast; linarith [Nat.le_ceil (((2 : ℝ) ^ (L + 2)) ^ (1 / (κ * η)))]
      exact h2.trans (by exact_mod_cast h1)
    have hpoweq : (2 : ℝ) ^ (L + 2) = (((2 : ℝ) ^ (L + 2)) ^ (1 / (κ * η))) ^ (κ * η) := by
      rw [← Real.rpow_mul (by positivity)]; field_simp [hκ_pos.ne', hη_pos.ne']; simp
    rw [hpoweq]
    calc (((2 : ℝ) ^ (L + 2)) ^ (1 / (κ * η))) ^ (κ * η)
        ≤ (N : ℝ) ^ (κ * η) := Real.rpow_le_rpow (by positivity) hN_rad (by positivity)
      _ = ((N : ℝ) ^ κ) ^ η := Real.rpow_mul hN_pos.le κ η
      _ ≤ R_w := Real.rpow_le_rpow (Real.rpow_pos_of_pos hN_pos κ).le hr_lo hη_pos.le
  have hRw_ge4 : 4 ≤ R_w := by
    have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (L + 2) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (L + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans hRw_ge_pow
  have hRw_pos : 0 < R_w := by linarith
  have ⟨_, _, _, hlogW_diff, hlogW_bd⟩ := hpart3 N m r H B hN1 hk_lo hk_hi hr_lo hr_hi hH_nn hH_hi hB
  -- Work on radius R_c := R_w / 2 ≥ 2 so logWB is DiffContOnCl on ball 0 R_c!
  set R_c : ℝ := R_w / 2
  have hRc_ge2 : 2 ≤ R_c := by dsimp [R_c]; linarith
  have hRc_pos : 0 < R_c := by linarith
  let rad : NNReal := ⟨R_c, hRc_pos.le⟩
  have hrad_pos : (0 : NNReal) < rad := by exact_mod_cast hRc_pos
  have hdc : DiffContOnCl ℂ logWB (Metric.ball (0 : ℂ) R_c) :=
    hlogW_diff.diffContOnCl_ball (Metric.closedBall_subset_ball (by dsimp [R_c]; linarith))
  have hfps : HasFPowerSeriesOnBall logWB (cauchyPowerSeries logWB 0 rad) 0 rad :=
    (hlogW_diff.mono (Metric.closedBall_subset_ball (by change R_c < R_w; dsimp [R_c]; linarith))).hasFPowerSeriesOnBall hrad_pos
  -- Taylor series converges at t = 1 ∈ eball 0 rad!
  have h1_ball : (1 : ℂ) ∈ Metric.eball (0 : ℂ) rad := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_one, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by change (0 : ℝ) < R_c; linarith)).mpr (by change (1 : ℝ) < R_c; linarith)
  have hhas_raw := hfps.hasSum h1_ball
  have hcoeff_match : ∀ i : ℕ, cauchyPowerSeries logWB 0 rad i (fun _ => (1 : ℂ)) =
      iteratedDeriv i logWB 0 / (i.factorial : ℂ) := fun i => by
    have hfac := hfps.factorial_smul (y := (1 : ℂ)) i
    have h1 : (i.factorial : ℂ) * cauchyPowerSeries logWB 0 rad i (fun _ => 1) = iteratedDeriv i logWB 0 := by
      simpa [nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hfac
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)) (by rwa [mul_comm])
  have hhas : HasSum (fun i : ℕ => iteratedDeriv i logWB 0 / (i.factorial : ℂ)) (logWB 1) := by
    simpa only [zero_add, hcoeff_match] using hhas_raw
  -- Cauchy bound on each coefficient: ‖a_i‖ ≤ (k / 16) * R_c^{-i}!
  have hcoeff_bd : ∀ i : ℕ, ‖iteratedDeriv i logWB 0 / (i.factorial : ℂ)‖ ≤
      ((k : ℝ) / 16) * (R_c⁻¹) ^ i := by
    intro i
    have hcb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (n := i) (c := 0) (R := R_c) (C := (1 / 16 : ℝ) * (k : ℝ)) hRc_pos hdc
      (fun z hz => hlogW_bd z (by
        rw [Metric.mem_closedBall, dist_zero_right]
        have : ‖z‖ = R_c := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        dsimp [R_c] at this; linarith))
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos i))]
    calc ‖iteratedDeriv i logWB 0‖ ≤ (i.factorial : ℝ) * ((1 / 16 : ℝ) * (k : ℝ)) / R_c ^ i := hcb
      _ = ((k : ℝ) / 16) * (R_c⁻¹) ^ i * (i.factorial : ℝ) := by rw [inv_pow, div_eq_mul_inv]; ring
  -- Tail sum from i = L + 1 to ∞ is ≤ (k / 8) * R_c^{-(L + 1)} ≤ (N⁻¹)^4!
  have htail_has : HasSum (fun j : ℕ => iteratedDeriv (j + (L + 1)) logWB 0 / ((j + (L + 1)).factorial : ℂ))
      (logWB 1 - ∑ i ∈ Finset.range (L + 1), iteratedDeriv i logWB 0 / (i.factorial : ℂ)) :=
    (hasSum_nat_add_iff' (L + 1)).mpr hhas
  have hgeom_sum : HasSum (fun j : ℕ => ((k : ℝ) / 16) * (R_c⁻¹) ^ (L + 1) * (R_c⁻¹) ^ j)
      (((k : ℝ) / 16) * (R_c⁻¹) ^ (L + 1) * (1 - R_c⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by rw [inv_lt_one_iff₀]; right; linarith)).mul_left _
  have hnorm_tail : ‖logWB 1 - ∑ i ∈ Finset.range (L + 1), iteratedDeriv i logWB 0 / (i.factorial : ℂ)‖ ≤
      ((k : ℝ) / 16) * (R_c⁻¹) ^ (L + 1) * (1 - R_c⁻¹)⁻¹ := by
    have hsumm : Summable (fun j : ℕ => ‖iteratedDeriv (j + (L + 1)) logWB 0 / ((j + (L + 1)).factorial : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
        calc ‖iteratedDeriv (j + (L + 1)) logWB 0 / ((j + (L + 1)).factorial : ℂ)‖
            ≤ ((k : ℝ) / 16) * (R_c⁻¹) ^ (j + (L + 1)) := hcoeff_bd (j + (L + 1))
          _ = ((k : ℝ) / 16) * (R_c⁻¹) ^ (L + 1) * (R_c⁻¹) ^ j := by rw [pow_add]; ring)
        hgeom_sum.summable
    have h1 := norm_tsum_le_tsum_norm hsumm
    rw [htail_has.tsum_eq] at h1
    refine h1.trans ?_
    rw [← hgeom_sum.tsum_eq]
    exact Summable.tsum_le_tsum (fun j => by
      calc ‖iteratedDeriv (j + (L + 1)) logWB 0 / ((j + (L + 1)).factorial : ℂ)‖
          ≤ ((k : ℝ) / 16) * (R_c⁻¹) ^ (j + (L + 1)) := hcoeff_bd (j + (L + 1))
        _ = ((k : ℝ) / 16) * (R_c⁻¹) ^ (L + 1) * (R_c⁻¹) ^ j := by rw [pow_add]; ring)
      hsumm hgeom_sum.summable
  -- Show (k / 16) * R_c^{-(L + 1)} * (1 - R_c⁻¹)⁻¹ ≤ (N⁻¹)^4!
  have hinv_le2 : (1 - R_c⁻¹)⁻¹ ≤ 2 := by
    have h1 : R_c⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hRc_pos (by norm_num)]; linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hRc_lb : (N : ℝ) ^ (5 : ℝ) ≤ R_c ^ (L + 1) := by
    have hL_ge : 5 / (κ * η) ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL)
    have h5_le : (5 : ℝ) ≤ (κ * η) * (L : ℝ) := by
      have hpos : 0 < κ * η := mul_pos hκ_pos hη_pos
      linarith [(div_le_iff₀ hpos).mp hL_ge]
    have hRw_ge_N : (N : ℝ) ^ (κ * η) ≤ R_w := by
      rw [Real.rpow_mul hN_pos.le]
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hN_pos κ).le hr_lo hη_pos.le
    have hN5_le_RwL : (N : ℝ) ^ (5 : ℝ) ≤ R_w ^ L := by
      calc (N : ℝ) ^ (5 : ℝ) ≤ (N : ℝ) ^ ((κ * η) * (L : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h5_le
        _ = ((N : ℝ) ^ (κ * η)) ^ (L : ℝ) := Real.rpow_mul hN_pos.le (κ * η) (L : ℝ)
        _ = ((N : ℝ) ^ (κ * η)) ^ L := Real.rpow_natCast _ L
        _ ≤ R_w ^ L := pow_le_pow_left₀ (by positivity) hRw_ge_N L
    have hratio : 1 ≤ R_w / (2 : ℝ) ^ (L + 1) := by
      rw [one_le_div (by positivity)]
      have hpow : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (L + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact hpow.trans hRw_ge_pow
    have hRc_eq : R_c ^ (L + 1) = (R_w / (2 : ℝ) ^ (L + 1)) * R_w ^ L := by
      dsimp [R_c]; rw [div_pow, pow_succ']; ring
    rw [hRc_eq]
    calc (N : ℝ) ^ (5 : ℝ) ≤ 1 * R_w ^ L := by rw [one_mul]; exact hN5_le_RwL
      _ ≤ (R_w / (2 : ℝ) ^ (L + 1)) * R_w ^ L := mul_le_mul_of_nonneg_right hratio (by positivity)
  calc ‖logWB 1 - ∑ i ∈ Finset.range (L + 1), iteratedDeriv i logWB 0 / (i.factorial : ℂ)‖
      ≤ ((k : ℝ) / 16) * (R_c⁻¹) ^ (L + 1) * 2 :=
        hnorm_tail.trans (mul_le_mul_of_nonneg_left hinv_le2 (by positivity))
    _ = ((k : ℝ) / 8) / R_c ^ (L + 1) := by rw [inv_pow, div_eq_mul_inv]; ring
    _ ≤ (N : ℝ) / (N : ℝ) ^ 5 := by
        rw [show (N : ℝ) ^ (5 : ℝ) = (N : ℝ) ^ (5 : ℕ) from Real.rpow_natCast _ 5] at hRc_lb
        exact div_le_div₀ (by linarith) (by linarith) (pow_pos hN_pos 5) hRc_lb
    _ = ((N : ℝ)⁻¹) ^ 4 := by rw [inv_pow]; field_simp [hN_pos.ne']

end StsE2E



