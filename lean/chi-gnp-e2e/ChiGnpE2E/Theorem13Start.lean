module

public import ChiGnpE2E.ColoringBridge
public import Mathlib.Tactic

/-!
# End-to-End Finite Engines for Theorem 1.3 (Breakdown at `p* = 2 / ln n`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Connects Paper 13's Section 9 breakdown proofs directly to native Mathlib `SimpleGraph (Fin n)`,
`SimpleGraph.chromaticNumber`, `gnpProb`, `gnmProb`, `indepSetCount`, and our proved
`harris_fkg_cov_decreasing`:

1. **Part (1) Finite Reduction & Tilted-i.i.d. Partition Bound:**
   - `gnpProb_chromaticNumber_le_bounded_classes` & `gnmProb_chromaticNumber_le_bounded_classes`:
     exact finite union-bound + class-splitting reduction
     `P(χ(G) ≤ k) ≤ E[I_{a+1}] + E[Y_{≤ a}(k) / k!]` in both `G(n, p)` and `G(n, m)`.
   - `card_maps_with_profile_mul_prod_factorial`: exact multinomial fiber identity
     `#{σ | |σ⁻¹(c)| = α c} * ∏ (α c)! = n!`.
   - `gnpExp_truncatedColoringCount_le_tilted_pow`: for every tilt `ν > 0`,
     `E[Y_{≤ a}(k)] ≤ (n! / ν^n) * (∑_{j=0}^a (ν^j / j!) (1 - p)^{C(j, 2)})^k`.
2. **Part (2) End-to-End Universal Second-Moment Explosion (`G(n, p)` and `G(n, m)`):**
   - `gnp_universal_coloring_second_moment_explosion` and
     `gnm_universal_coloring_second_moment_explosion`: for any coloring subset `A`, target class
     size `a`, and multiplicity cap `M₀`, proving
     `c₀^2 / (4 * M₀^2 * E[I_a]) ≤ E[Z_A^2] / E[Z_A]^2` directly on `SimpleGraph (Fin n)`.
3. **Part (4) End-to-End Harris–FKG Variance Explosion & `Var(I_a)` Overlap Decomposition:**
   - `gnp_coloringSubset_cov_indepSet_lower_bound` & `gnp_coloringSubset_var_lower_bound`:
     applies our proved `harris_fkg_cov_decreasing` directly to `Z_{without S}` and `1_{isIndepSet · S}`
     to obtain `Var(Z_A) / E[Z_A]^2 ≥ ((1 - (1-p)^{C(a,2)}) * N_a)^2 / Var(I_a)`.
   - `gnpCov_isIndepSet_eq_zero_of_inter_le_one` & `gnpVar_indepSetCount_eq_sum_overlap`:
     exact variance decomposition of `I_a` in `G(n, p)` showing pairs with `|S₁ ∩ S₂| ≤ 1` vanish
     identically.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped Classical

/-! ### Part 1: Coloring Subsets, Bounded Colorings, and Theorem 1.3(1) Reduction -/

/-- Number of proper colorings of `G` belonging to a fixed subset `A ⊆ (Fin n → Fin k)`. -/
noncomputable def coloringSubsetCount {n k : ℕ} (A : Finset (Fin n → Fin k))
    (G : SimpleGraph (Fin n)) : ℕ :=
  (A.filter (isProperMap G)).card

/-- All vertex assignments `σ : Fin n → Fin k` whose color classes all have size at most `a`. -/
def boundedColorings (n k a : ℕ) : Finset (Fin n → Fin k) :=
  (Finset.univ : Finset (Fin n → Fin k)).filter
    (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card ≤ a)

/-- Number of ordered proper `k`-colorings of `G` with all color classes of size at most `a`. -/
noncomputable def truncatedColoringCount {n : ℕ} (G : SimpleGraph (Fin n)) (k a : ℕ) : ℕ :=
  coloringSubsetCount (boundedColorings n k a) G

theorem coloringSubsetCount_eq_sum_indicator {n k : ℕ} (A : Finset (Fin n → Fin k))
    (G : SimpleGraph (Fin n)) :
    (coloringSubsetCount A G : ℝ) = ∑ σ ∈ A, if isProperMap G σ then (1 : ℝ) else 0 := by
  unfold coloringSubsetCount
  rw [Finset.sum_boole]

theorem coloringSubsetCount_antitone {n k : ℕ} (A : Finset (Fin n → Fin k)) :
    Antitone (fun G : SimpleGraph (Fin n) => (coloringSubsetCount A G : ℝ)) := by
  intro G₁ G₂ hle
  dsimp only
  rw [coloringSubsetCount_eq_sum_indicator, coloringSubsetCount_eq_sum_indicator]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h2 : isProperMap G₂ σ
  · simp [h2, isProperMap_antitone hle h2]
  · by_cases h1 : isProperMap G₁ σ <;> simp [h1, h2]

/-- Exact expectation of `coloringSubsetCount A` in `G(n, p)`. -/
theorem gnpExp_coloringSubsetCount {n k : ℕ} (p : ℝ) (A : Finset (Fin n → Fin k)) :
    gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))
      = ∑ σ ∈ A, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
  unfold gnpExp
  simp_rw [coloringSubsetCount_eq_sum_indicator, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← gnpProb_isProperMap p σ, gnpProb_eq_exp_indicator]
  rfl

/-- Exact expectation of `coloringSubsetCount A` in `G(n, m)`. -/
theorem gnmExp_coloringSubsetCount {n m k : ℕ} (A : Finset (Fin n → Fin k)) :
    gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))
      = ∑ σ ∈ A,
          ((n.choose 2 - ∑ c : Fin k, (colorClassFinset σ c).card.choose 2).choose m : ℝ)
            / ((n.choose 2).choose m : ℝ) := by
  unfold gnmExp
  simp_rw [coloringSubsetCount_eq_sum_indicator]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← gnmProb_isProperMap (n := n) (m := m) σ, gnmProb_eq_exp_indicator]
  rfl

/-- If `G` has no independent set of size `a + 1`, then every independent set has size `≤ a`. -/
theorem card_le_of_isIndepSet_of_indepSetCount_zero {n a : ℕ} {G : SimpleGraph (Fin n)}
    (h0 : indepSetCount G (a + 1) = 0) {S : Finset (Fin n)} (hS : isIndepSet G S) :
    S.card ≤ a := by
  by_contra hgt
  have hge : a + 1 ≤ S.card := Nat.lt_iff_add_one_le.mp (Nat.lt_of_not_ge hgt)
  rcases Finset.exists_subset_card_eq hge with ⟨T, hTS, hTcard⟩
  have hTind : isIndepSet G T := fun u hu v hv => hS u (hTS hu) v (hTS hv)
  have hmem : T ∈ ((Finset.univ : Finset (Fin n)).powersetCard (a + 1)).filter (isIndepSet G) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ T, hTcard⟩, hTind⟩
  have hpos : 0 < indepSetCount G (a + 1) := Finset.card_pos.mpr ⟨T, hmem⟩
  omega

/-- Class-splitting bound for `a`-truncated colorings: if `k ≤ n`, `1 ≤ a`, `G.Colorable k`,
and `I_{a+1}(G) = 0`, then `G` admits at least `k!` ordered `a`-bounded proper `k`-colorings. -/
theorem factorial_le_truncatedColoringCount_of_no_large_indep {n k a : ℕ}
    {G : SimpleGraph (Fin n)} (hkn : k ≤ n) (ha : 1 ≤ a)
    (hcol : G.Colorable k) (h0 : indepSetCount G (a + 1) = 0) :
    k.factorial ≤ truncatedColoringCount G k a := by
  rcases hcol with ⟨C⟩
  have hbdd : ∀ c : Fin k, (colorClassFinset (fun v => C v) c).card ≤ a := fun c =>
    card_le_of_isIndepSet_of_indepSetCount_zero h0 (isIndepSet_colorClassFinset C c)
  obtain ⟨τ, hprop, hsurj, hbddτ⟩ :=
    exists_surjective_properMap_of_bounded hkn ha (fun v => C v)
      (fun _ _ hadj => C.valid hadj) hbdd
  have hinj :
      Function.Injective (fun π : Equiv.Perm (Fin k) => (fun v : Fin n => π (τ v))) := by
    intro π₁ π₂ hEq
    apply Equiv.ext
    intro c
    rcases hsurj c with ⟨v, rfl⟩
    exact congrFun hEq v
  have hmaps :
      ∀ π : Equiv.Perm (Fin k),
        (fun v : Fin n => π (τ v)) ∈ (boundedColorings n k a).filter (isProperMap G) := by
    intro π
    rw [Finset.mem_filter, boundedColorings, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun c => ?_⟩, fun u v hadj heq => hprop u v hadj (π.injective heq)⟩
    have hclass : colorClassFinset (fun v => π (τ v)) c = colorClassFinset τ (π.symm c) := by
      ext v
      simp [colorClassFinset, ← Equiv.eq_symm_apply]
    rw [hclass]
    exact hbddτ (π.symm c)
  have hle :
      (Finset.univ : Finset (Equiv.Perm (Fin k))).card
        ≤ ((boundedColorings n k a).filter (isProperMap G)).card :=
    Finset.card_le_card_of_injOn (fun π v => π (τ v)) (fun π _ => hmaps π)
      (fun _ _ _ _ h => hinj h)
  simpa [truncatedColoringCount, coloringSubsetCount, Fintype.card_perm] using hle

/-- **Theorem 1.3(1) End-to-End Finite Reduction in `G(n, p)`:**
For `k ≤ n` and `1 ≤ a`,
`P(χ(G) ≤ k) ≤ C(n, a + 1) (1 - p)^{C(a + 1, 2)} + E[Y_{≤ a}(k) / k!]`. -/
theorem gnpProb_chromaticNumber_le_bounded_classes {n k a : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hkn : k ≤ n) (ha : 1 ≤ a) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ (n.choose (a + 1) : ℝ) * (1 - p) ^ ((a + 1).choose 2)
        + gnpExp n p (fun G => (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsub :
      gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
        ≤ gnpProb n p (fun G => (1 : ℝ) ≤ (indepSetCount G (a + 1) : ℝ)
            ∨ (1 : ℝ) ≤ (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ)) := by
    refine gnpProb_mono hp0 hp1 fun G hchi => ?_
    by_cases h0 : indepSetCount G (a + 1) = 0
    · right
      have hcol : G.Colorable k := (chromaticNumber_le_iff_colorable_bridge G).mp hchi
      have hle : (k.factorial : ℝ) ≤ (truncatedColoringCount G k a : ℝ) :=
        Nat.cast_le.mpr (factorial_le_truncatedColoringCount_of_no_large_indep hkn ha hcol h0)
      exact (one_le_div hfac_pos).mpr hle
    · left
      have hpos : 1 ≤ indepSetCount G (a + 1) := Nat.pos_of_ne_zero h0
      exact_mod_cast hpos
  have hunion := gnpProb_union_le (n := n) hp0 hp1
    (fun G => (1 : ℝ) ≤ (indepSetCount G (a + 1) : ℝ))
    (fun G => (1 : ℝ) ≤ (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ))
  have hm1 := gnpExp_markov (n := n) hp0 hp1 zero_lt_one
    (fun G => (indepSetCount G (a + 1) : ℝ)) (fun G => Nat.cast_nonneg _)
  have hm2 := gnpExp_markov (n := n) hp0 hp1 zero_lt_one
    (fun G => (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ)) (fun G => by positivity)
  rw [div_one, gnpExp_indepSetCount] at hm1
  rw [div_one] at hm2
  linarith

/-- **Theorem 1.3(1) End-to-End Finite Reduction in `G(n, m)`:**
For `k ≤ n` and `1 ≤ a`,
`P(χ(G) ≤ k) ≤ E[I_{a+1}] + E[Y_{≤ a}(k) / k!]`. -/
theorem gnmProb_chromaticNumber_le_bounded_classes {n m k a : ℕ}
    (hkn : k ≤ n) (ha : 1 ≤ a) :
    gnmProb n m (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ gnmExp n m (fun G => (indepSetCount G (a + 1) : ℝ))
        + gnmExp n m (fun G => (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsub :
      gnmProb n m (fun G => G.chromaticNumber ≤ (k : ℕ∞))
        ≤ gnmProb n m (fun G => (1 : ℝ) ≤ (indepSetCount G (a + 1) : ℝ)
            ∨ (1 : ℝ) ≤ (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ)) := by
    refine gnmProb_mono n m fun G hchi => ?_
    by_cases h0 : indepSetCount G (a + 1) = 0
    · right
      have hcol : G.Colorable k := (chromaticNumber_le_iff_colorable_bridge G).mp hchi
      have hle : (k.factorial : ℝ) ≤ (truncatedColoringCount G k a : ℝ) :=
        Nat.cast_le.mpr (factorial_le_truncatedColoringCount_of_no_large_indep hkn ha hcol h0)
      exact (one_le_div hfac_pos).mpr hle
    · left
      have hpos : 1 ≤ indepSetCount G (a + 1) := Nat.pos_of_ne_zero h0
      exact_mod_cast hpos
  have hunion := gnmProb_union_le n m
    (fun G => (1 : ℝ) ≤ (indepSetCount G (a + 1) : ℝ))
    (fun G => (1 : ℝ) ≤ (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ))
  have hm1 := gnmExp_markov (n := n) (m := m) zero_lt_one
    (fun G => (indepSetCount G (a + 1) : ℝ)) (fun G => Nat.cast_nonneg _)
  have hm2 := gnmExp_markov (n := n) (m := m) zero_lt_one
    (fun G => (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ)) (fun G => by positivity)
  rw [div_one] at hm1 hm2
  linarith

/-! ### Part 2: Exact Multinomial Profile Identity & Tilted-i.i.d. Partition-Function Bound -/

/-- Helper cast for extracting the second component of a dependent pair `Σ c, Fin (α c)`. -/
def sigmaCastFin {k : ℕ} {α : Fin k → ℕ} :
    ∀ (p : Σ c : Fin k, Fin (α c)) (c : Fin k), p.1 = c → Fin (α c)
  | ⟨_, i⟩, _, rfl => i

theorem sigma_mk_sigmaCastFin {k : ℕ} {α : Fin k → ℕ}
    (p : Σ c : Fin k, Fin (α c)) (c : Fin k) (h : p.1 = c) :
    (⟨c, sigmaCastFin p c h⟩ : Σ c : Fin k, Fin (α c)) = p := by
  rcases p with ⟨c', i⟩
  cases h
  rfl

theorem sigmaCastFin_eq_of_eq {k : ℕ} {α : Fin k → ℕ}
    {p : Σ c : Fin k, Fin (α c)} {c : Fin k} {i : Fin (α c)}
    (hp : p = ⟨c, i⟩) (h : p.1 = c) :
    sigmaCastFin p c h = i := by
  subst hp
  rfl

theorem sigma_right_inv_aux {n k : ℕ} {α : Fin k → ℕ}
    (σ : Fin n → Fin k) (g : ∀ c : Fin k, {v : Fin n // σ v = c} ≃ Fin (α c))
    (c : Fin k) (i : Fin (α c)) (v : Fin n) (hv : σ v = c)
    (h : (g c).symm i = ⟨v, hv⟩) :
    (⟨σ v, g (σ v) ⟨v, rfl⟩⟩ : Σ c : Fin k, Fin (α c)) = ⟨c, i⟩ := by
  subst hv
  have happ : g (σ v) ⟨v, rfl⟩ = i := by
    simpa [h] using (g (σ v)).apply_symm_apply i
  exact congrArg (fun x => (⟨σ v, x⟩ : Σ c : Fin k, Fin (α c))) happ

/-- Exact multinomial fiber identity: for any profile `α : Fin k → ℕ` summing to `n`,
`#{σ : Fin n → Fin k | ∀ c, |σ⁻¹(c)| = α c} * ∏ c, (α c)! = n!`. -/
theorem card_maps_with_profile_mul_prod_factorial {n k : ℕ} (α : Fin k → ℕ)
    (hsum : ∑ c : Fin k, α c = n) :
    ((Finset.univ : Finset (Fin n → Fin k)).filter
        (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = α c)).card
      * ∏ c : Fin k, (α c).factorial
    = n.factorial := by
  let S := {σ : Fin n → Fin k // ∀ c : Fin k, (colorClassFinset σ c).card = α c}
  let T := Σ (σ : S), ∀ c : Fin k, {v : Fin n // σ.1 v = c} ≃ Fin (α c)
  have hcard_sigma : Fintype.card (Σ c : Fin k, Fin (α c)) = n := by
    simp [Fintype.card_sigma, hsum]
  let e_base : Fin n ≃ Σ c : Fin k, Fin (α c) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sigma])
  let fiberEquiv (f : Fin n ≃ Σ c : Fin k, Fin (α c)) (c : Fin k) :
      {v : Fin n // (f v).1 = c} ≃ Fin (α c) :=
    { toFun := fun v => sigmaCastFin (f v.1) c v.2
      invFun := fun i => ⟨f.symm ⟨c, i⟩, by simp⟩
      left_inv := fun v => by
        ext
        have hpair : (⟨c, sigmaCastFin (f v.1) c v.2⟩ : Σ c : Fin k, Fin (α c)) = f v.1 :=
          sigma_mk_sigmaCastFin (f v.1) c v.2
        simp [hpair]
      right_inv := fun i => sigmaCastFin_eq_of_eq (f.apply_symm_apply ⟨c, i⟩) (by simp) }
  have hEquiv : (Fin n ≃ Σ c : Fin k, Fin (α c)) ≃ T :=
    { toFun := fun f =>
        let σ : Fin n → Fin k := fun v => (f v).1
        have hprof : ∀ c : Fin k, (colorClassFinset σ c).card = α c := fun c => by
          have hc1 : (colorClassFinset σ c).card = Fintype.card {v : Fin n // (f v).1 = c} := by
            simp [colorClassFinset, σ, Fintype.card_subtype]
          rw [hc1, Fintype.card_congr (fiberEquiv f c), Fintype.card_fin]
        ⟨⟨σ, hprof⟩, fun c => fiberEquiv f c⟩
      invFun := fun ⟨σ, g⟩ =>
        { toFun := fun v => ⟨σ.1 v, g (σ.1 v) ⟨v, rfl⟩⟩
          invFun := fun p => ((g p.1).symm p.2).1
          left_inv := fun v => by
            have := (g (σ.1 v)).symm_apply_apply ⟨v, rfl⟩
            exact congrArg Subtype.val this
          right_inv := fun p => by
            rcases p with ⟨c, i⟩
            exact sigma_right_inv_aux σ.1 g c i ((g c).symm i).1 ((g c).symm i).2 rfl }
      left_inv := fun f => by
        apply Equiv.ext
        intro v
        exact sigma_mk_sigmaCastFin (f v) (f v).1 rfl
      right_inv := fun ⟨σ, g⟩ => by
        apply Sigma.ext
        · rfl
        · refine heq_of_eq ?_
          funext c
          ext ⟨v, hv⟩
          cases hv
          rfl }
  have hL : Fintype.card (Fin n ≃ Σ c : Fin k, Fin (α c)) = n.factorial := by
    have hperm : (Fin n ≃ Σ c : Fin k, Fin (α c)) ≃ Equiv.Perm (Fin n) :=
      Equiv.equivCongr (Equiv.refl (Fin n)) e_base.symm
    rw [Fintype.card_congr hperm, Fintype.card_perm, Fintype.card_fin]
  have hR : Fintype.card T
      = Fintype.card S * ∏ c : Fin k, (α c).factorial := by
    rw [Fintype.card_sigma]
    have hconst : ∀ σ : S, Fintype.card (∀ c : Fin k, {v : Fin n // σ.1 v = c} ≃ Fin (α c))
        = ∏ c : Fin k, (α c).factorial := by
      intro σ
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun c _ => ?_
      have hc : Fintype.card {v : Fin n // σ.1 v = c} = Fintype.card (Fin (α c)) := by
        rw [Fintype.card_fin]
        have := σ.2 c
        simpa [colorClassFinset, Fintype.card_subtype] using this
      rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hc) (Equiv.refl _)),
        Fintype.card_perm, Fintype.card_fin]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hS : Fintype.card S
      = ((Finset.univ : Finset (Fin n → Fin k)).filter
          (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = α c)).card :=
    Fintype.card_subtype _
  rw [← hS, ← hR, ← Fintype.card_congr hEquiv, hL]

/-- **Exact Tilted-i.i.d. Partition-Function Upper Bound (Theorem 1.3(1)):**
For every `n, k, a`, `0 ≤ p ≤ 1`, and positive tilt `ν > 0`,
`E_{G(n,p)}[Y_{≤ a}(k)] ≤ (n! / ν^n) * (∑_{j=0}^a (ν^j / j!) (1 - p)^{C(j, 2)})^k`. -/
theorem gnpExp_truncatedColoringCount_le_tilted_pow {n k a : ℕ} {p ν : ℝ}
    (hp1 : p ≤ 1) (hν : 0 < ν) :
    gnpExp n p (fun G => (truncatedColoringCount G k a : ℝ))
      ≤ (n.factorial : ℝ) / ν ^ n
          * (∑ j ∈ Finset.range (a + 1), ν ^ j / (j.factorial : ℝ) * (1 - p) ^ (j.choose 2)) ^ k := by
  have h1p : 0 ≤ 1 - p := by linarith
  unfold truncatedColoringCount
  rw [gnpExp_coloringSubsetCount]
  let P := (Finset.univ : Finset (Fin k → Fin (a + 1))).filter
    (fun α => ∑ c : Fin k, (α c : ℕ) = n)
  -- Partition `boundedColorings n k a` by profile `α ∈ P`.
  have hpart :
      ∑ σ ∈ boundedColorings n k a, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
        = ∑ α ∈ P,
            (((Finset.univ : Finset (Fin n → Fin k)).filter
                (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))).card : ℝ)
              * (1 - p) ^ (∑ c : Fin k, (α c : ℕ).choose 2) := by
    have hbi :
        boundedColorings n k a
          = P.biUnion (fun α => (Finset.univ : Finset (Fin n → Fin k)).filter
              (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))) := by
      ext σ
      simp only [boundedColorings, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, P]
      constructor
      · intro hbdd
        refine ⟨fun c => ⟨(colorClassFinset σ c).card, Nat.lt_succ_of_le (hbdd c)⟩, ?_, fun c => rfl⟩
        have hdisj :
            (Finset.univ : Finset (Fin k)).biUnion (fun c => colorClassFinset σ c) = Finset.univ := by
          ext v; simp [colorClassFinset]
        have hcard := congrArg Finset.card hdisj
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
        · exact hcard
        · intro c₁ _ c₂ _ hne
          change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
      · rintro ⟨α, _, hprof⟩ c
        rw [hprof c]
        exact Nat.lt_succ_iff.mp (α c).isLt
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun α _ => ?_
      have hconst :
          ∑ σ ∈ (Finset.univ : Finset (Fin n → Fin k)).filter
              (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ)),
              (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
            = ∑ _σ ∈ (Finset.univ : Finset (Fin n → Fin k)).filter
                (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ)),
                (1 - p) ^ (∑ c : Fin k, (α c : ℕ).choose 2) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hprof := (Finset.mem_filter.mp hσ).2
        congr 1
        exact Finset.sum_congr rfl fun c _ => by rw [hprof c]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    · intro α₁ _ α₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      have hp1 := (Finset.mem_filter.mp h1).2
      have hp2 := (Finset.mem_filter.mp h2).2
      apply hne
      funext c
      exact Fin.ext ((hp1 c).symm.trans (hp2 c))
  rw [hpart]
  -- Rewrite each profile weight via `card_maps_with_profile_mul_prod_factorial` and insert `ν^n / ν^n`.
  have hrewrite :
      ∑ α ∈ P,
          (((Finset.univ : Finset (Fin n → Fin k)).filter
              (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))).card : ℝ)
            * (1 - p) ^ (∑ c : Fin k, (α c : ℕ).choose 2)
        = (n.factorial : ℝ) / ν ^ n
            * ∑ α ∈ P,
                ∏ c : Fin k, (ν ^ (α c : ℕ) / ((α c : ℕ).factorial : ℝ)
                  * (1 - p) ^ ((α c : ℕ).choose 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hsum : ∑ c : Fin k, (α c : ℕ) = n := (Finset.mem_filter.mp hα).2
    have hmult :
        (((Finset.univ : Finset (Fin n → Fin k)).filter
            (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))).card : ℝ)
          * ∏ c : Fin k, ((α c : ℕ).factorial : ℝ)
        = (n.factorial : ℝ) := by
      exact_mod_cast card_maps_with_profile_mul_prod_factorial (fun c => (α c : ℕ)) hsum
    have hprod_pos : (0 : ℝ) < ∏ c : Fin k, ((α c : ℕ).factorial : ℝ) :=
      Finset.prod_pos fun c _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hνn_pos : (0 : ℝ) < ν ^ n := pow_pos hν n
    have hcard_eq :
        (((Finset.univ : Finset (Fin n → Fin k)).filter
            (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = (α c : ℕ))).card : ℝ)
          = (n.factorial : ℝ) / ∏ c : Fin k, ((α c : ℕ).factorial : ℝ) :=
      eq_div_of_mul_eq (ne_of_gt hprod_pos) hmult
    have hprod_split :
        ∏ c : Fin k, (ν ^ (α c : ℕ) / ((α c : ℕ).factorial : ℝ)
            * (1 - p) ^ ((α c : ℕ).choose 2))
          = ν ^ n / (∏ c : Fin k, ((α c : ℕ).factorial : ℝ))
              * (1 - p) ^ (∑ c : Fin k, (α c : ℕ).choose 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, hsum]
    rw [hcard_eq, hprod_split]
    field_simp [ne_of_gt hνn_pos, ne_of_gt hprod_pos]
  rw [hrewrite]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ∑ α ∈ P,
        ∏ c : Fin k, (ν ^ (α c : ℕ) / ((α c : ℕ).factorial : ℝ)
          * (1 - p) ^ ((α c : ℕ).choose 2))
      ≤ ∑ α : Fin k → Fin (a + 1),
          ∏ c : Fin k, (ν ^ (α c : ℕ) / ((α c : ℕ).factorial : ℝ)
            * (1 - p) ^ ((α c : ℕ).choose 2)) :=
        Finset.sum_le_univ_sum_of_nonneg fun α =>
          Finset.prod_nonneg fun c _ => by positivity
    _ = (∑ j : Fin (a + 1), ν ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)
          * (1 - p) ^ ((j : ℕ).choose 2)) ^ k := by
        rw [← Fintype.prod_sum
          (fun (_ : Fin k) (j : Fin (a + 1)) =>
            ν ^ (j : ℕ) / ((j : ℕ).factorial : ℝ) * (1 - p) ^ ((j : ℕ).choose 2))]
        simp [Finset.prod_const]
    _ = (∑ j ∈ Finset.range (a + 1), ν ^ j / (j.factorial : ℝ)
          * (1 - p) ^ (j.choose 2)) ^ k := by
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun j => ν ^ j / (j.factorial : ℝ) * (1 - p) ^ (j.choose 2))]

/-! ### Part 3: End-to-End Universal Second-Moment Explosion (`Theorem 1.3(2)`) -/

/-- Number of color classes of `σ` having exact size `a`. -/
def classCountOfSize {n k : ℕ} (σ : Fin n → Fin k) (a : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun c => (colorClassFinset σ c).card = a)).card

/-- Number of proper colorings of `G` in `A` that contain the vertex set `S` as a color class. -/
noncomputable def withClassCount {n k : ℕ} (A : Finset (Fin n → Fin k))
    (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : ℕ :=
  (A.filter (fun σ => isProperMap G σ ∧ ∃ c : Fin k, colorClassFinset σ c = S)).card

/-- Number of proper colorings of `G` in `A` that do NOT contain `S` as a color class. -/
noncomputable def withoutClassCount {n k : ℕ} (A : Finset (Fin n → Fin k))
    (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : ℕ :=
  (A.filter (fun σ => isProperMap G σ ∧ ¬ ∃ c : Fin k, colorClassFinset σ c = S)).card

theorem withClassCount_eq_zero_of_not_isIndepSet {n k : ℕ} (A : Finset (Fin n → Fin k))
    (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) (hnot : ¬ isIndepSet G S) :
    withClassCount A S G = 0 := by
  unfold withClassCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ h
  rcases h with ⟨hprop, c, hclass⟩
  apply hnot
  intro u hu v hv hadj
  rw [← hclass] at hu hv
  have hu' : σ u = c := (Finset.mem_filter.mp hu).2
  have hv' : σ v = c := (Finset.mem_filter.mp hv).2
  exact hprop u v hadj (hu'.trans hv'.symm)

theorem coloringSubsetCount_eq_with_add_without {n k : ℕ} (A : Finset (Fin n → Fin k))
    (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    (coloringSubsetCount A G : ℝ)
      = (if isIndepSet G S then (withClassCount A S G : ℝ) else 0)
        + (withoutClassCount A S G : ℝ) := by
  have hnat : coloringSubsetCount A G = withClassCount A S G + withoutClassCount A S G := by
    unfold coloringSubsetCount withClassCount withoutClassCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2.2
  by_cases hind : isIndepSet G S
  · simp [hind, hnat]
  · simp [hind, withClassCount_eq_zero_of_not_isIndepSet A S G hind, hnat]

theorem withoutClassCount_antitone {n k : ℕ} (A : Finset (Fin n → Fin k))
    (S : Finset (Fin n)) :
    Antitone (fun G : SimpleGraph (Fin n) => (withoutClassCount A S G : ℝ)) := by
  intro G₁ G₂ hle
  unfold withoutClassCount
  refine Nat.cast_le.mpr (Finset.card_le_card fun σ hσ => ?_)
  simp only [Finset.mem_filter] at hσ ⊢
  exact ⟨hσ.1, isProperMap_antitone hle hσ.2.1, hσ.2.2⟩

/-- Pointwise double-counting sandwich for colorings with `1 ≤ m_a(σ) ≤ M₀`:
`Z_{A'}(G) ≤ ∑_{|S|=a} withClassCount A' S G ≤ M₀ * Z_A(G)`. -/
theorem sum_withClassCount_sandwich {n k a M₀ : ℕ} (A : Finset (Fin n → Fin k))
    (G : SimpleGraph (Fin n)) :
    let A' := A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)
    (coloringSubsetCount A' G : ℝ)
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (if isIndepSet G S then (withClassCount A' S G : ℝ) else 0)
    ∧ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        (if isIndepSet G S then (withClassCount A' S G : ℝ) else 0)
      ≤ (M₀ : ℝ) * (coloringSubsetCount A G : ℝ) := by
  intro A'
  have hsum_eq :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (if isIndepSet G S then (withClassCount A' S G : ℝ) else 0)
        = ∑ σ ∈ A'.filter (isProperMap G),
            (((Finset.univ : Finset (Fin n)).powersetCard a).filter
              (fun S => ∃ c : Fin k, colorClassFinset σ c = S)).card := by
    have hdrop :
        ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (if isIndepSet G S then (withClassCount A' S G : ℝ) else 0)
            = (withClassCount A' S G : ℝ) := by
      intro S _
      by_cases hind : isIndepSet G S
      · simp [hind]
      · simp [hind, withClassCount_eq_zero_of_not_isIndepSet A' S G hind]
    rw [Finset.sum_congr rfl hdrop]
    have hnat :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a, withClassCount A' S G
          = ∑ σ ∈ A'.filter (isProperMap G),
              (((Finset.univ : Finset (Fin n)).powersetCard a).filter
                (fun S => ∃ c : Fin k, colorClassFinset σ c = S)).card := by
      simp_rw [withClassCount, Finset.card_eq_sum_ones]
      trans (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ σ ∈ A'.filter (isProperMap G),
            if ∃ c : Fin k, colorClassFinset σ c = S then 1 else 0)
      · refine Finset.sum_congr rfl fun S _ => ?_
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hp : isProperMap G σ <;> by_cases he : ∃ c : Fin k, colorClassFinset σ c = S <;>
          simp [hp, he]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_filter]
    exact_mod_cast hnat
  rw [hsum_eq]
  constructor
  · have h1 :
        coloringSubsetCount A' G
          ≤ ∑ σ ∈ A'.filter (isProperMap G),
              (((Finset.univ : Finset (Fin n)).powersetCard a).filter
                (fun S => ∃ c : Fin k, colorClassFinset σ c = S)).card := by
      unfold coloringSubsetCount
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun σ hσ => ?_
      have hA' : σ ∈ A' := (Finset.mem_filter.mp hσ).1
      have hge1 : 1 ≤ classCountOfSize σ a := (Finset.mem_filter.mp hA').2.1
      unfold classCountOfSize at hge1
      have hne : ((Finset.univ : Finset (Fin k)).filter
          (fun c => (colorClassFinset σ c).card = a)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨c, hc⟩
      have hcard_c : (colorClassFinset σ c).card = a := (Finset.mem_filter.mp hc).2
      refine Finset.card_pos.mpr ⟨colorClassFinset σ c, ?_⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hcard_c⟩, c, rfl⟩
    exact_mod_cast h1
  · have h2 :
        ∑ σ ∈ A'.filter (isProperMap G),
            (((Finset.univ : Finset (Fin n)).powersetCard a).filter
              (fun S => ∃ c : Fin k, colorClassFinset σ c = S)).card
          ≤ M₀ * coloringSubsetCount A G := by
      calc
        ∑ σ ∈ A'.filter (isProperMap G),
            (((Finset.univ : Finset (Fin n)).powersetCard a).filter
              (fun S => ∃ c : Fin k, colorClassFinset σ c = S)).card
          ≤ ∑ _σ ∈ A'.filter (isProperMap G), M₀ := by
              refine Finset.sum_le_sum fun σ hσ => ?_
              have hA' : σ ∈ A' := (Finset.mem_filter.mp hσ).1
              have hleM : classCountOfSize σ a ≤ M₀ := (Finset.mem_filter.mp hA').2.2
              have hsub :
                  ((Finset.univ : Finset (Fin n)).powersetCard a).filter
                      (fun S => ∃ c : Fin k, colorClassFinset σ c = S)
                    ⊆ ((Finset.univ : Finset (Fin k)).filter
                        (fun c => (colorClassFinset σ c).card = a)).image (colorClassFinset σ) := by
                intro S hS
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
                rcases hS.2 with ⟨c, rfl⟩
                refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ c, hS.1.2⟩
              exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hleM)
        _ = (A'.filter (isProperMap G)).card * M₀ := by simp
        _ ≤ (A.filter (isProperMap G)).card * M₀ := by
              refine Nat.mul_le_mul_right M₀ (Finset.card_le_card fun σ hσ => ?_)
              simp only [A', Finset.mem_filter] at hσ ⊢
              exact ⟨hσ.1.1, hσ.2⟩
        _ = M₀ * coloringSubsetCount A G := by unfold coloringSubsetCount; ring
    exact_mod_cast h2

/-- **Theorem 1.3(2) End-to-End Universal Second-Moment Explosion in `G(n, p)`:**
For any coloring subset `A ⊆ (Fin n → Fin k)`, target class size `a`, multiplicity cap `M₀ > 0`,
and constant fraction `c₀ ≥ 0`, if `A' = {σ ∈ A | 1 ≤ m_a(σ) ≤ M₀}` satisfies
`(c₀ / 2) * Z_all_mean ≤ E[Z_{A'}]` and `0 < E[Z_A] ≤ Z_all_mean`, then
`c₀^2 / (4 * M₀^2 * (C(n, a) * (1 - p)^{C(a, 2)})) ≤ E[Z_A^2] / E[Z_A]^2`. -/
theorem gnp_universal_coloring_second_moment_explosion {n k a M₀ : ℕ} {p c₀ Z_all_mean : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM₀ : 0 < M₀) (hc₀ : 0 ≤ c₀)
    (A : Finset (Fin n → Fin k))
    (hEZA_pos : 0 < gnpExp n p (fun G => (coloringSubsetCount A G : ℝ)))
    (hEZA_le : gnpExp n p (fun G => (coloringSubsetCount A G : ℝ)) ≤ Z_all_mean)
    (hEI_pos : 0 < (n.choose a : ℝ) * (1 - p) ^ (a.choose 2))
    (hret : (c₀ / 2) * Z_all_mean
      ≤ gnpExp n p (fun G =>
          (coloringSubsetCount
            (A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)) G : ℝ))) :
    c₀ ^ 2 / (4 * (M₀ : ℝ) ^ 2 * ((n.choose a : ℝ) * (1 - p) ^ (a.choose 2)))
      ≤ gnpExp n p (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
          / (gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 := by
  let A' := A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)
  let ι := {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard a}
  let f : ι × SimpleGraph (Fin n) → ℝ := fun q =>
    if isIndepSet q.2 q.1.1 then Real.sqrt (gnpWeight n p q.2) * (withClassCount A' q.1.1 q.2 : ℝ) else 0
  let g : ι × SimpleGraph (Fin n) → ℝ := fun q =>
    if isIndepSet q.2 q.1.1 then Real.sqrt (gnpWeight n p q.2) else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × SimpleGraph (Fin n))) f g
  have hS_func : ∀ G : SimpleGraph (Fin n),
      ∑ S : ι, (if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0)
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            (if isIndepSet G S then (withClassCount A' S G : ℝ) else 0) := fun G => by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard a)
      (fun S => if isIndepSet G S then (withClassCount A' S G : ℝ) else 0)
  have hlhs :
      ∑ q : ι × SimpleGraph (Fin n), f q * g q
        = gnpExp n p (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            if isIndepSet G S then (withClassCount A' S G : ℝ) else 0) := by
    rw [Fintype.sum_prod_type_right]
    unfold gnpExp
    refine Finset.sum_congr rfl fun G _ => ?_
    dsimp only
    rw [← hS_func G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hind : isIndepSet G S.1
    · simp only [f, g, hind, ↓reduceIte]
      have hsq := Real.mul_self_sqrt (gnpWeight_nonneg hp0 hp1 G)
      calc
        Real.sqrt (gnpWeight n p G) * (withClassCount A' S.1 G : ℝ) * Real.sqrt (gnpWeight n p G)
            = (Real.sqrt (gnpWeight n p G) * Real.sqrt (gnpWeight n p G)) * (withClassCount A' S.1 G : ℝ) := by ring
        _ = gnpWeight n p G * (withClassCount A' S.1 G : ℝ) := by rw [hsq]
    · simp [f, g, hind]
  have hrhs_g :
      ∑ q : ι × SimpleGraph (Fin n), g q ^ 2 = (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ S : ι, ∑ G : SimpleGraph (Fin n), g (S, G) ^ 2 = (1 - p) ^ (a.choose 2) := by
      intro S
      have h1 : ∑ G : SimpleGraph (Fin n), g (S, G) ^ 2 = gnpProb n p (fun G => isIndepSet G S.1) := by
        rw [gnpProb_eq_exp_indicator]
        unfold gnpExp
        refine Finset.sum_congr rfl fun G _ => ?_
        by_cases hind : isIndepSet G S.1
        · simp [g, hind, Real.sq_sqrt (gnpWeight_nonneg hp0 hp1 G)]
        · simp [g, hind]
      rw [h1, gnpProb_isIndepSet, (Finset.mem_powersetCard.mp S.2).2]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrhs_f :
      ∑ q : ι × SimpleGraph (Fin n), f q ^ 2
        ≤ (M₀ : ℝ) ^ 2 * gnpExp n p (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
    rw [Fintype.sum_prod_type_right]
    unfold gnpExp
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun G _ => ?_
    have hstep1 :
        ∑ S : ι, f (S, G) ^ 2
          = gnpWeight n p G * ∑ S : ι, (if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hind : isIndepSet G S.1
      · simp [f, hind, mul_pow, Real.sq_sqrt (gnpWeight_nonneg hp0 hp1 G)]
      · simp [f, hind]
    have hstep2 :
        ∑ S : ι, (if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2
          ≤ (∑ S : ι, if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun S _ => by split_ifs <;> positivity
    have hstep3 :
        (∑ S : ι, if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2
          ≤ ((M₀ : ℝ) * (coloringSubsetCount A G : ℝ)) ^ 2 := by
      rw [hS_func G]
      have hs_nn : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (if isIndepSet G S then (withClassCount A' S G : ℝ) else 0) :=
        Finset.sum_nonneg fun S _ => by split_ifs <;> positivity
      exact pow_le_pow_left₀ hs_nn (sum_withClassCount_sandwich A G).2 2
    rw [hstep1]
    calc
      gnpWeight n p G * ∑ S : ι, (if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2
          ≤ gnpWeight n p G * ((M₀ : ℝ) * (coloringSubsetCount A G : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) (gnpWeight_nonneg hp0 hp1 G)
      _ = (M₀ : ℝ) ^ 2 * (gnpWeight n p G * (coloringSubsetCount A G : ℝ) ^ 2) := by ring
  have hES_ge :
      (c₀ / 2) * Z_all_mean
        ≤ gnpExp n p (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            if isIndepSet G S then (withClassCount A' S G : ℝ) else 0) :=
    le_trans hret (gnpExp_mono hp0 hp1 fun G => (sum_withClassCount_sandwich A G).1)
  rw [hlhs, hrhs_g] at hcs
  have hZall_pos : 0 < Z_all_mean := lt_of_lt_of_le hEZA_pos hEZA_le
  have hsq :
      ((c₀ / 2) * Z_all_mean) ^ 2
        ≤ (M₀ : ℝ) ^ 2 * gnpExp n p (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
            * ((n.choose a : ℝ) * (1 - p) ^ (a.choose 2)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hES_ge 2
    exact le_trans h1 (le_trans hcs (mul_le_mul_of_nonneg_right hrhs_f hEI_pos.le))
  have hsq2 :
      (c₀ * gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
        ≤ (4 * (M₀ : ℝ) ^ 2 * ((n.choose a : ℝ) * (1 - p) ^ (a.choose 2)))
            * gnpExp n p (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
    have hle := mul_le_mul_of_nonneg_left hEZA_le hc₀
    have hle2 := pow_le_pow_left₀ (by positivity) hle 2
    nlinarith
  have hM₀_real : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hden_pos : 0 < 4 * (M₀ : ℝ) ^ 2 * ((n.choose a : ℝ) * (1 - p) ^ (a.choose 2)) := by positivity
  rw [div_le_div_iff₀ hden_pos (pow_pos hEZA_pos 2)]
  nlinarith

/-- **Theorem 1.3(2) End-to-End Universal Second-Moment Explosion in `G(n, m)`:**
Exact fixed-edge twin of `gnp_universal_coloring_second_moment_explosion`. -/
theorem gnm_universal_coloring_second_moment_explosion {n m k a M₀ : ℕ} {c₀ Z_all_mean : ℝ}
    (hm : m ≤ n.choose 2) (hM₀ : 0 < M₀) (hc₀ : 0 ≤ c₀)
    (A : Finset (Fin n → Fin k))
    (hEZA_pos : 0 < gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)))
    (hEZA_le : gnmExp n m (fun G => (coloringSubsetCount A G : ℝ)) ≤ Z_all_mean)
    (hEI_pos : 0 < gnmExp n m (fun G => (indepSetCount G a : ℝ)))
    (hret : (c₀ / 2) * Z_all_mean
      ≤ gnmExp n m (fun G =>
          (coloringSubsetCount
            (A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)) G : ℝ))) :
    c₀ ^ 2 / (4 * (M₀ : ℝ) ^ 2 * gnmExp n m (fun G => (indepSetCount G a : ℝ)))
      ≤ gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
          / (gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 := by
  let A' := A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)
  let N_m : ℝ := ((n.choose 2).choose m : ℝ)
  have hNm_pos : 0 < N_m := Nat.cast_pos.mpr (Nat.choose_pos hm)
  let P_m : SimpleGraph (Fin n) → ℝ := fun G => if G.edgeFinset.card = m then N_m⁻¹ else 0
  have hPm_nn : ∀ G, 0 ≤ P_m G := fun G => by dsimp only [P_m]; split_ifs <;> positivity
  have hgnm_as_sum : ∀ h : SimpleGraph (Fin n) → ℝ,
      gnmExp n m h = ∑ G : SimpleGraph (Fin n), P_m G * h G := by
    intro h
    unfold gnmExp
    rw [div_eq_inv_mul, Finset.mul_sum]
    trans (∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => G.edgeFinset.card = m),
        N_m⁻¹ * h G)
    · refine Finset.sum_congr (by ext G; simp [graphsWithEdges]) fun _ _ => rfl
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun G _ => by
        dsimp only [P_m]
        by_cases hcard : G.edgeFinset.card = m <;> simp [hcard]
  let ι := {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard a}
  let f : ι × SimpleGraph (Fin n) → ℝ := fun q =>
    if isIndepSet q.2 q.1.1 then Real.sqrt (P_m q.2) * (withClassCount A' q.1.1 q.2 : ℝ) else 0
  let g : ι × SimpleGraph (Fin n) → ℝ := fun q =>
    if isIndepSet q.2 q.1.1 then Real.sqrt (P_m q.2) else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × SimpleGraph (Fin n))) f g
  have hS_func : ∀ G : SimpleGraph (Fin n),
      ∑ S : ι, (if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0)
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            (if isIndepSet G S then (withClassCount A' S G : ℝ) else 0) := fun G => by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard a)
      (fun S => if isIndepSet G S then (withClassCount A' S G : ℝ) else 0)
  have hlhs :
      ∑ q : ι × SimpleGraph (Fin n), f q * g q
        = gnmExp n m (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            if isIndepSet G S then (withClassCount A' S G : ℝ) else 0) := by
    rw [hgnm_as_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [← hS_func G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hind : isIndepSet G S.1
    · simp only [f, g, hind, ↓reduceIte]
      have hsq := Real.mul_self_sqrt (hPm_nn G)
      calc
        Real.sqrt (P_m G) * (withClassCount A' S.1 G : ℝ) * Real.sqrt (P_m G)
            = (Real.sqrt (P_m G) * Real.sqrt (P_m G)) * (withClassCount A' S.1 G : ℝ) := by ring
        _ = P_m G * (withClassCount A' S.1 G : ℝ) := by rw [hsq]
    · simp [f, g, hind]
  have hrhs_g :
      ∑ q : ι × SimpleGraph (Fin n), g q ^ 2 = gnmExp n m (fun G => (indepSetCount G a : ℝ)) := by
    rw [hgnm_as_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [indepSetCount_eq_sum_indicator, Finset.mul_sum]
    rw [show (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        P_m G * if isIndepSet G S then (1 : ℝ) else 0)
      = ∑ S : ι, P_m G * if isIndepSet G S.1 then (1 : ℝ) else 0 by
        rw [Finset.univ_eq_attach]
        exact (Finset.sum_attach _ _).symm]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hind : isIndepSet G S.1
    · simp [g, hind, Real.sq_sqrt (hPm_nn G)]
    · simp [g, hind]
  have hrhs_f :
      ∑ q : ι × SimpleGraph (Fin n), f q ^ 2
        ≤ (M₀ : ℝ) ^ 2 * gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
    rw [hgnm_as_sum, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun G _ => ?_
    have hstep1 :
        ∑ S : ι, f (S, G) ^ 2
          = P_m G * ∑ S : ι, (if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hind : isIndepSet G S.1
      · simp [f, hind, mul_pow, Real.sq_sqrt (hPm_nn G)]
      · simp [f, hind]
    have hstep2 :
        ∑ S : ι, (if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2
          ≤ (∑ S : ι, if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun S _ => by split_ifs <;> positivity
    have hstep3 :
        (∑ S : ι, if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2
          ≤ ((M₀ : ℝ) * (coloringSubsetCount A G : ℝ)) ^ 2 := by
      rw [hS_func G]
      have hs_nn : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (if isIndepSet G S then (withClassCount A' S G : ℝ) else 0) :=
        Finset.sum_nonneg fun S _ => by split_ifs <;> positivity
      exact pow_le_pow_left₀ hs_nn (sum_withClassCount_sandwich A G).2 2
    rw [hstep1]
    calc
      P_m G * ∑ S : ι, (if isIndepSet G S.1 then (withClassCount A' S.1 G : ℝ) else 0) ^ 2
          ≤ P_m G * ((M₀ : ℝ) * (coloringSubsetCount A G : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) (hPm_nn G)
      _ = (M₀ : ℝ) ^ 2 * (P_m G * (coloringSubsetCount A G : ℝ) ^ 2) := by ring
  have hES_ge :
      (c₀ / 2) * Z_all_mean
        ≤ gnmExp n m (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            if isIndepSet G S then (withClassCount A' S G : ℝ) else 0) := by
    refine le_trans hret ?_
    unfold gnmExp
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun G _ => (sum_withClassCount_sandwich A G).1) (Nat.cast_nonneg _)
  rw [hlhs, hrhs_g] at hcs
  have hZall_pos : 0 < Z_all_mean := lt_of_lt_of_le hEZA_pos hEZA_le
  have hsq :
      ((c₀ / 2) * Z_all_mean) ^ 2
        ≤ (M₀ : ℝ) ^ 2 * gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2)
            * gnmExp n m (fun G => (indepSetCount G a : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hES_ge 2
    exact le_trans h1 (le_trans hcs (mul_le_mul_of_nonneg_right hrhs_f hEI_pos.le))
  have hsq2 :
      (c₀ * gnmExp n m (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
        ≤ (4 * (M₀ : ℝ) ^ 2 * gnmExp n m (fun G => (indepSetCount G a : ℝ)))
            * gnmExp n m (fun G => (coloringSubsetCount A G : ℝ) ^ 2) := by
    have hle := mul_le_mul_of_nonneg_left hEZA_le hc₀
    have hle2 := pow_le_pow_left₀ (by positivity) hle 2
    nlinarith
  have hM₀_real : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hden_pos : 0 < 4 * (M₀ : ℝ) ^ 2 * gnmExp n m (fun G => (indepSetCount G a : ℝ)) := by
    positivity
  rw [div_le_div_iff₀ hden_pos (pow_pos hEZA_pos 2)]
  nlinarith

/-! ### Part 4: End-to-End Harris–FKG Variance Explosion & `Var(I_a)` Overlap Decomposition -/

/-- **Theorem 1.3(4) Step 1 (End-to-End Harris–FKG Covariance Lower Bound):**
For any coloring subset `A ⊆ (Fin n → Fin k)` (in particular `A = boundedColorings n k α_+`)
and any class size `a` in `G(n, p)`, applying our proved `harris_fkg_cov_decreasing` yields
`(1 - (1 - p)^{C(a, 2)}) * ∑_{|S|=a} E[withClassCount A S] ≤ Cov(Z_A, I_a)`. -/
theorem gnp_coloringSubset_cov_indepSet_lower_bound {n k a : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin n → Fin k)) :
    (1 - (1 - p) ^ (a.choose 2))
      * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          gnpExp n p (fun G => (withClassCount A S G : ℝ))
      ≤ gnpCov n p
          (fun G => (coloringSubsetCount A G : ℝ))
          (fun G => (indepSetCount G a : ℝ)) := by
  have hcov_sum :
      gnpCov n p (fun G => (coloringSubsetCount A G : ℝ)) (fun G => (indepSetCount G a : ℝ))
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            gnpCov n p (fun G => (coloringSubsetCount A G : ℝ))
              (fun G => if isIndepSet G S then (1 : ℝ) else 0) := by
    have hind : (fun G => (indepSetCount G a : ℝ))
        = (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            if isIndepSet G S then (1 : ℝ) else 0) := by
      funext G; exact indepSetCount_eq_sum_indicator G a
    rw [hind]
    exact gnpCov_sum_right p _ _ _
  rw [hcov_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have hScard : S.card = a := (Finset.mem_powersetCard.mp hS).2
  let indS : SimpleGraph (Fin n) → ℝ := fun G => if isIndepSet G S then (1 : ℝ) else 0
  let Zin : SimpleGraph (Fin n) → ℝ :=
    fun G => if isIndepSet G S then (withClassCount A S G : ℝ) else 0
  let Zout : SimpleGraph (Fin n) → ℝ := fun G => (withoutClassCount A S G : ℝ)
  have hdecomp : (fun G => (coloringSubsetCount A G : ℝ)) = fun G => Zin G + Zout G := by
    funext G
    exact coloringSubsetCount_eq_with_add_without A S G
  have hind_anti : Antitone indS := by
    intro G₁ G₂ hle
    dsimp only [indS]
    by_cases h2 : isIndepSet G₂ S
    · simp [h2, isIndepSet_antitone hle h2]
    · by_cases h1 : isIndepSet G₁ S <;> simp [h1, h2]
  have hfkg : 0 ≤ gnpCov n p Zout indS :=
    harris_fkg_cov_decreasing hp0 hp1 Zout indS (withoutClassCount_antitone A S) hind_anti
  have hZin_eq : Zin = fun G => (withClassCount A S G : ℝ) := by
    funext G
    dsimp only [Zin]
    by_cases hind : isIndepSet G S
    · simp [hind]
    · simp [hind, withClassCount_eq_zero_of_not_isIndepSet A S G hind]
  have hcov_in :
      gnpCov n p Zin indS
        = (1 - (1 - p) ^ (a.choose 2)) * gnpExp n p (fun G => (withClassCount A S G : ℝ)) := by
    rw [gnpCov_eq_exp_mul_sub]
    have hprod : gnpExp n p (fun G => Zin G * indS G) = gnpExp n p Zin := by
      unfold gnpExp
      refine Finset.sum_congr rfl fun G _ => ?_
      dsimp only [Zin, indS]
      by_cases hind : isIndepSet G S <;> simp [hind]
    have hEind : gnpExp n p indS = (1 - p) ^ (a.choose 2) := by
      rw [← gnpProb_eq_exp_indicator, gnpProb_isIndepSet, hScard]
    rw [hprod, hEind, hZin_eq]
    ring
  change (1 - (1 - p) ^ (a.choose 2)) * gnpExp n p (fun G => (withClassCount A S G : ℝ))
    ≤ gnpCov n p (fun G => (coloringSubsetCount A G : ℝ)) indS
  rw [hdecomp, gnpCov_add_left, hcov_in]
  linarith

/-- **Theorem 1.3(4) Step 2 (End-to-End Harris–FKG Variance Explosion in `G(n, p)`):**
For any coloring subset `A` (in particular `boundedColorings n k α_+`) with `E[Z_A] > 0`
and `Var(I_a) > 0`, letting `N_a = (∑_{|S|=a} E[withClassCount A S]) / E[Z_A]`,
`((1 - (1 - p)^{C(a, 2)}) * N_a)^2 / Var(I_a) ≤ Var(Z_A) / E[Z_A]^2`. -/
theorem gnp_coloringSubset_var_lower_bound {n k a : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin n → Fin k))
    (hEZ_pos : 0 < gnpExp n p (fun G => (coloringSubsetCount A G : ℝ)))
    (hVarI_pos : 0 < gnpVar n p (fun G => (indepSetCount G a : ℝ))) :
    let N_a :=
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        gnpExp n p (fun G => (withClassCount A S G : ℝ)))
        / gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))
    ((1 - (1 - p) ^ (a.choose 2)) * N_a) ^ 2
        / gnpVar n p (fun G => (indepSetCount G a : ℝ))
      ≤ gnpVar n p (fun G => (coloringSubsetCount A G : ℝ))
          / (gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))) ^ 2 := by
  intro N_a
  have h1p : 0 ≤ 1 - p := by linarith
  have hpow_le : (1 - p) ^ (a.choose 2) ≤ 1 := pow_le_one₀ h1p (by linarith)
  have h1m_nn : 0 ≤ 1 - (1 - p) ^ (a.choose 2) := by linarith
  have hsum_nn :
      0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            gnpExp n p (fun G => (withClassCount A S G : ℝ)) :=
    Finset.sum_nonneg fun S _ => gnpExp_nonneg hp0 hp1 fun G => Nat.cast_nonneg _
  have hcov := gnp_coloringSubset_cov_indepSet_lower_bound (k := k) (a := a) hp0 hp1 A
  have hcs := gnpCov_sq_le_var_mul_var hp0 hp1
    (fun G => (coloringSubsetCount A G : ℝ)) (fun G => (indepSetCount G a : ℝ))
  have hcov_rewr :
      (1 - (1 - p) ^ (a.choose 2)) * N_a * gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))
        ≤ gnpCov n p (fun G => (coloringSubsetCount A G : ℝ))
            (fun G => (indepSetCount G a : ℝ)) := by
    have hEZ_ne : gnpExp n p (fun G => (coloringSubsetCount A G : ℝ)) ≠ 0 := ne_of_gt hEZ_pos
    have hcancel :
        (1 - (1 - p) ^ (a.choose 2)) * N_a * gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))
          = (1 - (1 - p) ^ (a.choose 2)) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
                gnpExp n p (fun G => (withClassCount A S G : ℝ)) := by
      dsimp only [N_a]
      field_simp [hEZ_ne]
    rw [hcancel]
    exact hcov
  have hN_nn : 0 ≤ N_a := div_nonneg hsum_nn hEZ_pos.le
  have hsq :
      ((1 - (1 - p) ^ (a.choose 2)) * N_a * gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))) ^ 2
        ≤ gnpVar n p (fun G => (coloringSubsetCount A G : ℝ))
            * gnpVar n p (fun G => (indepSetCount G a : ℝ)) :=
    le_trans (pow_le_pow_left₀ (by positivity) hcov_rewr 2) hcs
  rw [div_le_div_iff₀ hVarI_pos (pow_pos hEZ_pos 2)]
  nlinarith

/-- Edge intersection identity for two vertex subsets: `E(S₁) ∩ E(S₂) = E(S₁ ∩ S₂)`. -/
theorem indepEdges_inter {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    indepEdges S₁ ∩ indepEdges S₂ = indepEdges (S₁ ∩ S₂) := by
  ext e
  simp only [Finset.mem_inter, mem_indepEdges_iff]
  constructor
  · rintro ⟨⟨hd, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hd, fun v hv => ⟨h1 v hv, h2 v hv⟩⟩
  · rintro ⟨hd, h12⟩
    exact ⟨⟨hd, fun v hv => (h12 v hv).1⟩, ⟨hd, fun v hv => (h12 v hv).2⟩⟩

/-- Exact joint probability in `G(n, p)` that two sets `S₁, S₂` are simultaneously independent. -/
theorem gnpProb_isIndepSet_and {n : ℕ} (p : ℝ) (S₁ S₂ : Finset (Fin n)) :
    gnpProb n p (fun G => isIndepSet G S₁ ∧ isIndepSet G S₂)
      = (1 - p) ^ (S₁.card.choose 2 + S₂.card.choose 2 - (S₁ ∩ S₂).card.choose 2) := by
  have hcard_union :
      (indepEdges S₁ ∪ indepEdges S₂).card
        = S₁.card.choose 2 + S₂.card.choose 2 - (S₁ ∩ S₂).card.choose 2 := by
    have h1 := Finset.card_union_add_card_inter (indepEdges S₁) (indepEdges S₂)
    rw [indepEdges_inter, card_indepEdges, card_indepEdges, card_indepEdges] at h1
    omega
  have hsub := gnpProb_sub_edges p (∅ : Finset (Sym2 (Fin n))) (indepEdges S₁ ∪ indepEdges S₂)
    (Finset.empty_subset _)
    (Finset.union_subset (indepEdges_subset_edgePairs S₁) (indepEdges_subset_edgePairs S₂))
    (Finset.disjoint_empty_left _)
  rw [Finset.card_empty, pow_zero, one_mul, hcard_union] at hsub
  convert hsub using 1
  unfold gnpProb
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp [isIndepSet_iff_disjoint_edgeFinset]

/-- Exact covariance of two independent-set indicators in `G(n, p)`. -/
theorem gnpCov_isIndepSet {n : ℕ} (p : ℝ) (S₁ S₂ : Finset (Fin n)) :
    gnpCov n p
        (fun G => if isIndepSet G S₁ then (1 : ℝ) else 0)
        (fun G => if isIndepSet G S₂ then (1 : ℝ) else 0)
      = (1 - p) ^ (S₁.card.choose 2 + S₂.card.choose 2 - (S₁ ∩ S₂).card.choose 2)
        - (1 - p) ^ (S₁.card.choose 2 + S₂.card.choose 2) := by
  rw [gnpCov_eq_exp_mul_sub]
  have hprod :
      gnpExp n p (fun G => (if isIndepSet G S₁ then (1 : ℝ) else 0)
          * (if isIndepSet G S₂ then (1 : ℝ) else 0))
        = gnpProb n p (fun G => isIndepSet G S₁ ∧ isIndepSet G S₂) := by
    rw [gnpProb_eq_exp_indicator]
    unfold gnpExp
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases h1 : isIndepSet G S₁ <;> by_cases h2 : isIndepSet G S₂ <;> simp [h1, h2]
  rw [hprod, gnpProb_isIndepSet_and, ← gnpProb_eq_exp_indicator, ← gnpProb_eq_exp_indicator,
    gnpProb_isIndepSet, gnpProb_isIndepSet, pow_add]

/-- Pairs of subsets overlapping in at most 1 vertex are independent (zero covariance in `G(n, p)`). -/
theorem gnpCov_isIndepSet_eq_zero_of_inter_le_one {n : ℕ} (p : ℝ) {S₁ S₂ : Finset (Fin n)}
    (hinter : (S₁ ∩ S₂).card ≤ 1) :
    gnpCov n p
        (fun G => if isIndepSet G S₁ then (1 : ℝ) else 0)
        (fun G => if isIndepSet G S₂ then (1 : ℝ) else 0) = 0 := by
  rw [gnpCov_isIndepSet]
  have h0 : (S₁ ∩ S₂).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [h0]

/-- **Theorem 1.3(4) Step 3 (Exact `Var(I_a)` Overlap Decomposition in `G(n, p)`):**
All pairs with `|S₁ ∩ S₂| ≤ 1` drop out identically, leaving only overlaps `|S₁ ∩ S₂| ≥ 2`. -/
theorem gnpVar_indepSetCount_eq_sum_overlap (n a : ℕ) (p : ℝ) :
    gnpVar n p (fun G => (indepSetCount G a : ℝ))
      = ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ S₂ ∈ ((Finset.univ : Finset (Fin n)).powersetCard a).filter
              (fun S₂ => 2 ≤ (S₁ ∩ S₂).card),
            ((1 - p) ^ (2 * a.choose 2 - (S₁ ∩ S₂).card.choose 2)
              - (1 - p) ^ (2 * a.choose 2)) := by
  unfold gnpVar
  have hind : (fun G => (indepSetCount G a : ℝ))
      = (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          if isIndepSet G S then (1 : ℝ) else 0) := by
    funext G; exact indepSetCount_eq_sum_indicator G a
  rw [hind, gnpCov_sum_right]
  have hsymm : ∀ f g : SimpleGraph (Fin n) → ℝ, gnpCov n p f g = gnpCov n p g f := fun f g => by
    rw [gnpCov_eq_exp_mul_sub, gnpCov_eq_exp_mul_sub]
    have hmul : gnpExp n p (fun G => f G * g G) = gnpExp n p (fun G => g G * f G) := by
      unfold gnpExp
      exact Finset.sum_congr rfl fun G _ => by ring
    rw [hmul, mul_comm]
  have hdouble :
      ∑ S₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          gnpCov n p
            (fun G => ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
              if isIndepSet G S₁ then (1 : ℝ) else 0)
            (fun G => if isIndepSet G S₂ then (1 : ℝ) else 0)
        = ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            ∑ S₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
              gnpCov n p
                (fun G => if isIndepSet G S₁ then (1 : ℝ) else 0)
                (fun G => if isIndepSet G S₂ then (1 : ℝ) else 0) := by
    trans (∑ S₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          gnpCov n p
            (fun G => if isIndepSet G S₁ then (1 : ℝ) else 0)
            (fun G => if isIndepSet G S₂ then (1 : ℝ) else 0))
    · refine Finset.sum_congr rfl fun S₂ _ => ?_
      rw [hsymm, gnpCov_sum_right]
      refine Finset.sum_congr rfl fun S₁ _ => hsymm _ _
    · exact Finset.sum_comm
  rw [hdouble]
  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
  have hc₁ : S₁.card = a := (Finset.mem_powersetCard.mp hS₁).2
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
  have hc₂ : S₂.card = a := (Finset.mem_powersetCard.mp hS₂).2
  by_cases hge2 : 2 ≤ (S₁ ∩ S₂).card
  · simp only [hge2, ↓reduceIte]
    rw [gnpCov_isIndepSet, hc₁, hc₂, two_mul]
  · simp only [hge2, ↓reduceIte]
    exact gnpCov_isIndepSet_eq_zero_of_inter_le_one p (by omega)

end ChiGnpE2E
