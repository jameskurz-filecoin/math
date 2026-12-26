module

public import ChiGnpE2E.TiltedLocalCLT
public import Mathlib.Tactic

/-!
# End-to-End Asymptotic Proof of Paper 13 Theorem 1.3 (Breakdown at `p* = 2 / ln n`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves all four parts of Paper 13's Theorem 1.3 completely end-to-end over native Mathlib
`SimpleGraph (Fin n)`, `SimpleGraph.chromaticNumber`, `gnpProb`, `gnmProb`, `indepSetCount`,
`truncatedColoringCount`, and `Filter.Tendsto ... Filter.atTop`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical

/-! ### Part 1: Exact Paper 13 Definitions (`Z_all`, `Z_{≤ M}`, `K_all`, `K_{≤ α_+}`, `N_a`) -/

/-- Expected number of unordered proper `k`-colorings `Z_all(k) = Y_all(k) / k!` in `G(n, p)`. -/
noncomputable def Z_all_gnp (n k : ℕ) (p : ℝ) : ℝ :=
  gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / (k.factorial : ℝ))

/-- Expected number of unordered `M`-bounded proper `k`-colorings `Z_{≤ M}(k) = Y_{≤ M}(k) / k!` in `G(n, p)`. -/
noncomputable def Z_trunc_gnp (n k M : ℕ) (p : ℝ) : ℝ :=
  gnpExp n p (fun G => (truncatedColoringCount G k M : ℝ) / (k.factorial : ℝ))

/-- Expected number of unordered proper `k`-colorings `Z_all(k) = Y_all(k) / k!` in `G(n, m)`. -/
noncomputable def Z_all_gnm (n m k : ℕ) : ℝ :=
  gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / (k.factorial : ℝ))

/-- Expected number of size-`a` color classes in a random coloring from the `M`-truncated first-moment law. -/
noncomputable def expectedClassCount (n k M a : ℕ) (p : ℝ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      gnpExp n p (fun G => (withClassCount (boundedColorings n k M) S G : ℝ)))
    / gnpExp n p (fun G => (truncatedColoringCount G k M : ℝ))

theorem gnpExp_div_const {n : ℕ} (p C : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p (fun G => f G / C) = gnpExp n p f / C := by
  unfold gnpExp
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun G _ => by ring

theorem Z_all_gnp_eq_div_factorial (n k : ℕ) (p : ℝ) :
    Z_all_gnp n k p = gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ)) / (k.factorial : ℝ) :=
  gnpExp_div_const p (k.factorial : ℝ) _

theorem Z_trunc_gnp_eq_div_factorial (n k M : ℕ) (p : ℝ) :
    Z_trunc_gnp n k M p = gnpExp n p (fun G => (truncatedColoringCount G k M : ℝ)) / (k.factorial : ℝ) :=
  gnpExp_div_const p (k.factorial : ℝ) _

theorem Z_trunc_gnp_le_Z_all_gnp {n k M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Z_trunc_gnp n k M p ≤ Z_all_gnp n k p := by
  rw [Z_trunc_gnp_eq_div_factorial, Z_all_gnp_eq_div_factorial]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine gnpExp_mono hp0 hp1 fun G => ?_
  rw [truncatedColoringCount, coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ => by
    split_ifs <;> positivity

/-- Every graph `G` on `Fin n` has at least `n!` proper `1`-bounded `n`-colorings (all bijections!). -/
theorem factorial_le_truncatedColoringCount_self {n M : ℕ} (hM : 1 ≤ M) (G : SimpleGraph (Fin n)) :
    n.factorial ≤ truncatedColoringCount G n M := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard, truncatedColoringCount, coloringSubsetCount]
  let f : Equiv.Perm (Fin n) → (Fin n → Fin n) := fun e => (e : Fin n → Fin n)
  have hf_inj : Function.Injective f := fun e₁ e₂ h => Equiv.ext (congrFun h)
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).image f
      ⊆ (boundedColorings n n M).filter (isProperMap G) := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨e, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, fun u v hadj => e.injective.ne (G.ne_of_adj hadj)⟩
    rw [boundedColorings, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c => ?_⟩
    have hcc : colorClassFinset (f e) c = {e.symm c} := by
      ext v
      simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, f]
      exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    rw [hcc, Finset.card_singleton]; exact hM
  calc
    Fintype.card (Equiv.Perm (Fin n))
        = ((Finset.univ : Finset (Equiv.Perm (Fin n))).image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    _ ≤ ((boundedColorings n n M).filter (isProperMap G)).card := Finset.card_le_card hsub

/-- Consequently, `Z_trunc_gnp n n M p ≥ 1` and `Z_all_gnp n n p ≥ 1` whenever `1 ≤ M` and `0 ≤ p ≤ 1`. -/
theorem one_le_Z_trunc_gnp_self {n M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ Z_trunc_gnp n n M p := by
  have h1 : gnpExp n p (fun _ => (1 : ℝ)) = 1 := gnpExp_const p 1
  rw [← h1]
  refine gnpExp_mono hp0 hp1 fun G => ?_
  rw [one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  exact_mod_cast factorial_le_truncatedColoringCount_self hM G

theorem one_le_Z_all_gnp_self {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ Z_all_gnp n n p :=
  le_trans (one_le_Z_trunc_gnp_self le_rfl hp0 hp1) (Z_trunc_gnp_le_Z_all_gnp hp0 hp1)

/-- Exact Paper 13 unrestricted first-moment threshold:
`K_all_gnp c n := min {k ≥ 1 : E_{G(n, c / ln n)}[Z_all(k)] ≥ 1}`. -/
noncomputable def K_all_gnp (c : ℝ) (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ Z_all_gnp n k (c / Real.log n) then Nat.find h else n

/-- Exact Paper 13 `α_+`-truncated first-moment threshold:
`K_trunc_gnp c n := min {k ≥ 1 : E_{G(n, c / ln n)}[Z_{≤ α_+}(k)] ≥ 1}`. -/
noncomputable def K_trunc_gnp (c : ℝ) (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ Z_trunc_gnp n k (alphaPlus c n) (c / Real.log n) then Nat.find h else n

theorem K_all_gnp_spec {c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hp0 : 0 ≤ c / Real.log n) (hp1 : c / Real.log n ≤ 1) :
    1 ≤ K_all_gnp c n
      ∧ 1 ≤ Z_all_gnp n (K_all_gnp c n) (c / Real.log n)
      ∧ (∀ k : ℕ, 1 ≤ k → k < K_all_gnp c n → Z_all_gnp n k (c / Real.log n) < 1) := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ Z_all_gnp n k (c / Real.log n) :=
    ⟨n, hn, one_le_Z_all_gnp_self hp0 hp1⟩
  have hdef : K_all_gnp c n = Nat.find hex := by simp only [K_all_gnp, hex, ↓reduceDIte]
  rw [hdef]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2, fun k hk1 hlt => ?_⟩
  have hmin := Nat.find_min hex hlt
  by_contra hge
  push Not at hge
  exact hmin ⟨hk1, hge⟩

theorem K_trunc_gnp_spec {c : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ alphaPlus c n)
    (hp0 : 0 ≤ c / Real.log n) (hp1 : c / Real.log n ≤ 1) :
    1 ≤ K_trunc_gnp c n
      ∧ 1 ≤ Z_trunc_gnp n (K_trunc_gnp c n) (alphaPlus c n) (c / Real.log n)
      ∧ (∀ k : ℕ, 1 ≤ k → k < K_trunc_gnp c n →
          Z_trunc_gnp n k (alphaPlus c n) (c / Real.log n) < 1) := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ Z_trunc_gnp n k (alphaPlus c n) (c / Real.log n) :=
    ⟨n, hn, one_le_Z_trunc_gnp_self ha hp0 hp1⟩
  have hdef : K_trunc_gnp c n = Nat.find hex := by simp only [K_trunc_gnp, hex, ↓reduceDIte]
  rw [hdef]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2, fun k hk1 hlt => ?_⟩
  have hmin := Nat.find_min hex hlt
  by_contra hge
  push Not at hge
  exact hmin ⟨hk1, hge⟩

theorem K_all_gnp_le_K_trunc_gnp {c : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ alphaPlus c n)
    (hp0 : 0 ≤ c / Real.log n) (hp1 : c / Real.log n ≤ 1) :
    K_all_gnp c n ≤ K_trunc_gnp c n := by
  have hall := K_all_gnp_spec hn hp0 hp1
  have htr := K_trunc_gnp_spec hn ha hp0 hp1
  by_contra hgt
  push Not at hgt
  have hlt := hall.2.2 (K_trunc_gnp c n) htr.1 hgt
  have hle := Z_trunc_gnp_le_Z_all_gnp (n := n) (k := K_trunc_gnp c n) (M := alphaPlus c n) hp0 hp1
  linarith

/-! ### Part 2: Non-Circular Saddle-Point, Equitable Profile, & Threshold Asymptotics -/

theorem sum_card_colorClassFinset {n k : ℕ} (σ : Fin n → Fin k) :
    ∑ c : Fin k, (colorClassFinset σ c).card = n := by
  have hpart : (Finset.univ : Finset (Fin k)).biUnion (colorClassFinset σ) = Finset.univ := by
    ext v; simp [colorClassFinset]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (colorClassFinset σ) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hc := Finset.card_biUnion hdisj
  rw [hpart, Finset.card_univ, Fintype.card_fin] at hc
  exact hc.symm

/-- **Cauchy–Schwarz / Jensen Universal Upper Bound on `Z_all(k)`:**
For EVERY `n`, `k ≥ 1`, and `0 ≤ p < 1` with `q = -ln (1 - p)`:
`Z_all_gnp n k p ≤ exp (n * (ln k - q * (n / k - 1) / 2))`. -/
theorem Z_all_gnp_le_jensen {n k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let q := -Real.log (1 - p)
    Z_all_gnp n k p ≤ Real.exp ((n : ℝ) * (Real.log (k : ℝ) - q * ((n : ℝ) / (k : ℝ) - 1) / 2)) := by
  intro q
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_nn : 0 ≤ q := by
    dsimp only [q]; linarith [Real.log_nonpos h1p_pos.le (by linarith : 1 - p ≤ 1)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Z_all_gnp_eq_div_factorial]
  have hexp_eq : gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      = ∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
    have h1 : (fun G : SimpleGraph (Fin n) => (Fintype.card (G.Coloring (Fin k)) : ℝ))
        = fun G => (coloringSubsetCount (Finset.univ : Finset (Fin n → Fin k)) G : ℝ) := by
      funext G; rw [card_coloring_eq_sum_proper, coloringSubsetCount_eq_sum_indicator]
    rw [h1, gnpExp_coloringSubsetCount]
  rw [hexp_eq]
  have hsum_le :
      ∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
        ≤ ((k : ℝ) ^ n) * Real.exp (-q * ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2)) := by
    have hterm : ∀ σ : Fin n → Fin k,
        (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          ≤ Real.exp (-q * ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2)) := by
      intro σ
      have hpow_exp : (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          = Real.exp (-q * ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)) := by
        rw [← Real.exp_log (pow_pos h1p_pos _), Real.log_pow]; dsimp only [q]; congr 1; ring
      rw [hpow_exp]
      refine Real.exp_le_exp.mpr ?_
      have hsum_card : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by
        exact_mod_cast sum_card_colorClassFinset σ
      have hcs : ((n : ℝ)) ^ 2 ≤ (k : ℝ) * ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
          (fun _ => (1 : ℝ)) (fun c => ((colorClassFinset σ c).card : ℝ))
        simpa [hsum_card] using h
      have hch_sum :
          ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
            = (∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 - (n : ℝ)) / 2 := by
        rw [Nat.cast_sum]
        have hpt : ∀ c : Fin k, (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
            = (((colorClassFinset σ c).card : ℝ) ^ 2 - ((colorClassFinset σ c).card : ℝ)) / 2 := fun c => by
          rw [choose_two_cast]; ring
        simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_card]
      have hlb : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2
          ≤ ((∑ c : Fin k, (colorClassFinset σ c).card.choose 2 : ℕ) : ℝ) := by
        rw [hch_sum]
        have hsq_ge : (n : ℝ) ^ 2 / (k : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 :=
          (div_le_iff₀ hk_pos).mpr (by linarith)
        have hrew : (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2 = ((n : ℝ) ^ 2 / (k : ℝ) - (n : ℝ)) / 2 := by
          field_simp [ne_of_gt hk_pos]
        rw [hrew]; linarith
      nlinarith
    calc
      ∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
          ≤ ∑ _σ : Fin n → Fin k, Real.exp (-q * ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2)) :=
            Finset.sum_le_sum fun σ _ => hterm σ
      _ = ((k : ℝ) ^ n) * Real.exp (-q * ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
  have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hkn_exp : (k : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (k : ℝ)) := by
    rw [← Real.exp_log (pow_pos hk_pos n), Real.log_pow]
  calc
    (∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)) / (k.factorial : ℝ)
        ≤ (∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)) / 1 :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => pow_nonneg h1p_pos.le _) zero_lt_one hfac_ge1
    _ = ∑ σ : Fin n → Fin k, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := div_one _
    _ ≤ ((k : ℝ) ^ n) * Real.exp (-q * ((n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2)) := hsum_le
    _ = Real.exp ((n : ℝ) * (Real.log (k : ℝ) - q * ((n : ℝ) / (k : ℝ) - 1) / 2)) := by
          rw [hkn_exp, ← Real.exp_add]; congr 1; ring

/-- **Single Equitable Profile Lower Bound on `Z_{≤ M}(k)`:**
Whenever `2 ≤ n`, `1 ≤ k ≤ n`, `n / k + 1 ≤ M`, and `0 ≤ p < 1`:
`exp (n * (ln k - q * (n / k + 1) / 2) - k * (2 * ln n + 4)) ≤ Z_trunc_gnp n k M p`. -/
theorem Z_trunc_gnp_ge_equitable {n k M : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : n / k + 1 ≤ M) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let q := -Real.log (1 - p)
    Real.exp ((n : ℝ) * (Real.log (k : ℝ) - q * ((n : ℝ) / (k : ℝ) + 1) / 2)
        - (k : ℝ) * (2 * Real.log (n : ℝ) + 5))
      ≤ Z_trunc_gnp n k M p := by
  intro q
  have h1p_pos : 0 < 1 - p := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set b := n / k
  set r := n % k
  have hb1 : 1 ≤ b := Nat.div_pos hkn hk1
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv_mod : k * b + r = n := by
    have := Nat.div_add_mod n k; omega
  let α : Fin k → ℕ := fun c => if (c : ℕ) < r then b + 1 else b
  have hα_sum : ∑ c : Fin k, α c = n := by
    have hsplit : ∑ c : Fin k, α c = (∑ c : Fin k, if (c : ℕ) < r then 1 else 0) + ∑ _c : Fin k, b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [α]; split_ifs <;> omega
    have hrcard : ∑ c : Fin k, (if (c : ℕ) < r then 1 else 0) = r := by
      rw [Finset.sum_boole]
      have hfilt : ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => (c : ℕ) < r)).card = r := by
        trans (Finset.range r).card
        · refine Finset.card_bij (fun c _ => (c : ℕ)) ?_ ?_ ?_
          · intro c hc; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hc).2
          · intro c₁ _ c₂ _ h; exact Fin.ext h
          · intro i hi
            rw [Finset.mem_range] at hi
            exact ⟨⟨i, lt_trans hi hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
        · exact Finset.card_range r
      simpa using hfilt
    rw [hsplit, hrcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hα_le_M : ∀ c : Fin k, α c ≤ M := fun c => by
    dsimp only [α]; split_ifs <;> omega
  let F := (Finset.univ : Finset (Fin n → Fin k)).filter (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card = α c)
  have hF_sub : F ⊆ boundedColorings n k M := by
    intro σ hσ
    rw [boundedColorings, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c => ?_⟩
    rw [(Finset.mem_filter.mp hσ).2 c]; exact hα_le_M c
  rw [Z_trunc_gnp_eq_div_factorial]
  have htr_eq : gnpExp n p (fun G => (truncatedColoringCount G k M : ℝ))
      = ∑ σ ∈ boundedColorings n k M, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
    simpa [truncatedColoringCount] using gnpExp_coloringSubsetCount p (boundedColorings n k M)
  rw [htr_eq]
  have hsum_ge :
      (F.card : ℝ) * (1 - p) ^ (∑ c : Fin k, (α c).choose 2)
        ≤ ∑ σ ∈ boundedColorings n k M, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
    calc
      (F.card : ℝ) * (1 - p) ^ (∑ c : Fin k, (α c).choose 2)
          = ∑ _σ ∈ F, (1 - p) ^ (∑ c : Fin k, (α c).choose 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ σ ∈ F, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) := by
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have hpt := (Finset.mem_filter.mp hσ).2
            simp only [hpt]
      _ ≤ ∑ σ ∈ boundedColorings n k M, (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => pow_nonneg h1p_pos.le _
  have hmult : (F.card : ℝ) * ∏ c : Fin k, ((α c).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast card_maps_with_profile_mul_prod_factorial α hα_sum
  have hprod_pos : (0 : ℝ) < ∏ c : Fin k, ((α c).factorial : ℝ) :=
    Finset.prod_pos fun c _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hFcard : (F.card : ℝ) = (n.factorial : ℝ) / ∏ c : Fin k, ((α c).factorial : ℝ) :=
    eq_div_of_mul_eq (ne_of_gt hprod_pos) hmult
  have hterm_pos : 0 < (F.card : ℝ) * (1 - p) ^ (∑ c : Fin k, (α c).choose 2) / (k.factorial : ℝ) := by
    rw [hFcard]; positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right hsum_ge (Nat.cast_nonneg _))
  rw [← Real.exp_log hterm_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [hFcard, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (ne_of_gt (pow_pos h1p_pos _)),
    Real.log_div (by positivity) (ne_of_gt hprod_pos),
    Real.log_pow, Real.log_prod fun c _ => by positivity]
  have hlog_n : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have hst := Stirling.le_factorial_stirling n
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_gt_three]
    have hle : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
      have h1 : ((n : ℝ) / Real.exp 1) ^ n * 1 ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
        have hnn : 0 ≤ ((n : ℝ) / Real.exp 1) ^ n := by positivity
        nlinarith
      linarith
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow, Real.log_div (ne_of_gt hn_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog
    linarith
  have hlog_k : Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
    have hle : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k)) hle
    rwa [Real.log_pow] at hlog
  have hlog_prod :
      ∑ c : Fin k, Real.log ((α c).factorial : ℝ)
        ≤ (n : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (n : ℝ) + (k : ℝ) * (Real.log (n : ℝ) + 5) := by
    have hpt : ∀ c : Fin k,
        Real.log ((α c).factorial : ℝ)
          ≤ (α c : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (α c : ℝ) + (Real.log (n : ℝ) + 5) := by
      intro c
      have hα_pos : 1 ≤ α c := by dsimp only [α]; split_ifs <;> omega
      have hα_le_n : α c ≤ n := by
        calc α c ≤ ∑ j : Fin k, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
          _ = n := hα_sum
      have hrob := log_factorial_le_robbins hα_pos
      have hsq : Real.log (2 * Real.pi) / 2 + Real.log (α c : ℝ) / 2 ≤ Real.log (n : ℝ) / 2 + 2 := by
        have h1 : 2 * Real.pi * (α c : ℝ) ≤ 8 * (n : ℝ) := by
          have : (α c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hα_le_n
          nlinarith [Real.pi_lt_four]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at h2
        have hlog8 : Real.log 8 ≤ 4 := by
          have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
          rw [h8, Real.log_pow]
          have h2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          push_cast; linarith
        linarith
      have h12 : 1 / (12 * (α c : ℝ)) ≤ 1 := by
        have : (1 : ℝ) ≤ (α c : ℝ) := by exact_mod_cast hα_pos
        rw [div_le_one (by positivity)]; linarith
      have hα_le_s1 : (α c : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
        have hb_le : (b : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
        dsimp only [α]; split_ifs
        · push_cast; linarith
        · linarith
      have hlog_α : (α c : ℝ) * Real.log (α c : ℝ) ≤ (α c : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + 2 := by
        have hs_pos : 0 < (n : ℝ) / (k : ℝ) := by positivity
        have h1 : Real.log (α c : ℝ) - Real.log ((n : ℝ) / (k : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
          rw [← Real.log_div (by positivity) (ne_of_gt hs_pos)]
          have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (α c : ℝ) / ((n : ℝ) / (k : ℝ)))
          have h2 : (α c : ℝ) / ((n : ℝ) / (k : ℝ)) - 1 ≤ (k : ℝ) / (n : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ hs_pos]
            have : (1 + (k : ℝ) / (n : ℝ)) * ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (k : ℝ) + 1 := by
              field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]
            linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α c))
        have hα_s : (α c : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ 1 + (k : ℝ) / (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hα_le_s1 (by positivity : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ))
          have hcan : ((n : ℝ) / (k : ℝ) + 1) * ((k : ℝ) / (n : ℝ)) = 1 + (k : ℝ) / (n : ℝ) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]
          linarith
        have hkn_le1 : (k : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast hkn
        linarith
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn)
      linarith
    calc
      ∑ c : Fin k, Real.log ((α c).factorial : ℝ)
          ≤ ∑ c : Fin k, ((α c : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (α c : ℝ) + (Real.log (n : ℝ) + 5)) :=
            Finset.sum_le_sum fun c _ => hpt c
      _ = (∑ c : Fin k, (α c : ℝ)) * Real.log ((n : ℝ) / (k : ℝ))
            - (∑ c : Fin k, (α c : ℝ)) + (k : ℝ) * (Real.log (n : ℝ) + 5) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = (n : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) - (n : ℝ) + (k : ℝ) * (Real.log (n : ℝ) + 5) := by
            have hcast : ∑ c : Fin k, (α c : ℝ) = (n : ℝ) := by exact_mod_cast hα_sum
            rw [hcast]
  have hch_ub : ((∑ c : Fin k, (α c).choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2 := by
    rw [Nat.cast_sum]
    have hpt : ∀ c : Fin k, (((α c).choose 2 : ℕ) : ℝ) ≤ (α c : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2 := fun c => by
      rw [choose_two_cast]
      have hb_le : (b : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
      have hle : (α c : ℝ) - 1 ≤ (n : ℝ) / (k : ℝ) + 1 := by
        dsimp only [α]; split_ifs <;> (push_cast; linarith)
      have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α c))
      linarith
    calc
      ∑ c : Fin k, (((α c).choose 2 : ℕ) : ℝ)
          ≤ ∑ c : Fin k, (α c : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2 := Finset.sum_le_sum fun c _ => hpt c
      _ = (∑ c : Fin k, (α c : ℝ)) * (((n : ℝ) / (k : ℝ) + 1) / 2) := by
            simp_rw [mul_div_assoc, ← Finset.sum_mul]
      _ = (n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2 := by
            have hcast : ∑ c : Fin k, (α c : ℝ) = (n : ℝ) := by exact_mod_cast hα_sum
            rw [hcast]; ring
  have hlog_div : Real.log ((n : ℝ) / (k : ℝ)) = Real.log (n : ℝ) - Real.log (k : ℝ) :=
    Real.log_div (ne_of_gt hn_pos) (ne_of_gt hk_pos)
  have hlog_k_le_n : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hq_term :
      ((∑ c : Fin k, (α c).choose 2 : ℕ) : ℝ) * Real.log (1 - p)
        ≥ -q * ((n : ℝ) * ((n : ℝ) / (k : ℝ) + 1) / 2) := by
    have hlog_eq : Real.log (1 - p) = -q := by dsimp only [q]; ring
    rw [hlog_eq]
    have hq_nn : 0 ≤ q := by
      dsimp only [q]; linarith [Real.log_nonpos h1p_pos.le (by linarith : 1 - p ≤ 1)]
    nlinarith
  rw [hlog_div] at hlog_prod
  nlinarith

/-- Helper 1 for non-circular interior mode: `100 * σ₀^2 ≤ a₀` whenever `200 * σ₀^2 ≤ finMean`. -/
theorem tilted_mode_lower_of_mean {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / 100)
    (ha₀_le : a₀ ≤ M)
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (hs_lo : 200 * (1 / Real.sqrt q) ^ 2 ≤ finMean M (tiltedPMF M ν q))
    (hs_leM : finMean M (tiltedPMF M ν q) ≤ (M : ℝ)) :
    100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ) := by
  set σ₀ := 1 / Real.sqrt q
  set w := tiltedPMF M ν q
  set s := finMean M w
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  have hwa₀_le1 : w a₀ ≤ 1 := by
    have hmem : a₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ha₀_le)
    calc w a₀ ≤ ∑ a ∈ Finset.range (M + 1), w a :=
          Finset.single_le_sum (fun a _ => tiltedPMF_nonneg M hν q a) hmem
      _ = 1 := tiltedPMF_sum_eq_one M hν q
  have hrew_diff : s - (a₀ : ℝ) = ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) * w a := by
    dsimp only [s, w]; unfold finMean
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, tiltedPMF_sum_eq_one M hν q, mul_one]
  by_contra hlt
  push Not at hlt
  have ha₀_ltM : a₀ < M := by
    have : (a₀ : ℝ) < (M : ℝ) := by linarith [sq_nonneg σ₀]
    exact_mod_cast this
  have hmode_r : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ := hdec a₀ le_rfl ha₀_ltM
  have hpart : Finset.range (M + 1) = Finset.range a₀ ∪ Finset.Icc a₀ M := by
    ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range a₀) (Finset.Icc a₀ M) := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hleft_np : ∑ a ∈ Finset.range a₀, ((a : ℝ) - (a₀ : ℝ)) * w a ≤ 0 :=
    Finset.sum_nonpos fun a ha => mul_nonpos_of_nonpos_of_nonneg
      (by
        have hle : (a : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (Finset.mem_range.mp ha).le
        linarith)
      (tiltedPMF_nonneg M hν q a)
  have hright_le : ∑ a ∈ Finset.Icc a₀ M, ((a : ℝ) - (a₀ : ℝ)) * w a ≤ 20 * σ₀ ^ 2 := by
    have hbij : ∑ a ∈ Finset.Icc a₀ M, ((a : ℝ) - (a₀ : ℝ)) * w a
        = ∑ u ∈ Finset.range (M - a₀ + 1), (u : ℝ) * w (a₀ + u) := by
      refine Finset.sum_nbij (fun a => a - a₀) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega
      · intro a₁ h1 a₂ h2 heq
        dsimp only at heq
        have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
        omega
      · intro u hu
        have hu' := Finset.mem_range.mp (Finset.mem_coe.mp hu)
        exact ⟨a₀ + u, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.le_add_right a₀ u, by omega⟩),
          Nat.add_sub_cancel_left a₀ u⟩
      · intro a ha
        have ha' := Finset.mem_Icc.mp ha
        have hsub : a₀ + (a - a₀) = a := Nat.add_sub_of_le ha'.1
        rw [hsub, Nat.cast_sub ha'.1]
    rw [hbij]
    calc
      ∑ u ∈ Finset.range (M - a₀ + 1), (u : ℝ) * w (a₀ + u)
          ≤ ∑ u ∈ Finset.range (M - a₀ + 1),
              w a₀ * ((u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hu_le : a₀ + u ≤ M := by have := Finset.mem_range.mp hu; omega
            have hw_eq : w (a₀ + u) = tiltedWeight ν q (a₀ + u) / tiltedZ M ν q := by
              simp [w, tiltedPMF, hu_le]
            have hwa_eq : w a₀ = tiltedWeight ν q a₀ / tiltedZ M ν q := by
              simp [w, tiltedPMF, ha₀_le]
            rw [hw_eq, hwa_eq]
            have hle := tiltedWeight_add_le hν hq0.le a₀ hmode_r u
            have hdiv := div_le_div_of_nonneg_right hle hZ_pos.le
            have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg u)
            calc (u : ℝ) * (tiltedWeight ν q (a₀ + u) / tiltedZ M ν q)
                ≤ (u : ℝ) * (tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) / tiltedZ M ν q) := hmul
              _ = tiltedWeight ν q a₀ / tiltedZ M ν q * ((u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) := by ring
      _ = w a₀ * ∑ u ∈ Finset.range (M - a₀ + 1), (u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
            rw [Finset.mul_sum]
      _ ≤ 1 * (20 * σ₀ ^ 2) :=
            mul_le_mul hwa₀_le1 (gaussian_tail_moment_sums_le hq0 hq1 (M - a₀ + 1)).2.1
              (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
      _ = 20 * σ₀ ^ 2 := one_mul _
  rw [hpart, Finset.sum_union hdisj] at hrew_diff
  nlinarith

/-- Helper 2A: Case `Δ₀ ≤ 10 / σ₀` gives `∑_{u=1}^{a₀} u * w(a₀ - u) ≤ 1800 * σ₀`. -/
theorem tilted_mode_left_tail_small_step {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / (18000 : ℝ) ^ 2)
    (ha₀_le : a₀ ≤ M) (ha₀_lo : 100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ))
    (hmode_l : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀)
    (hΔ : Real.log (tiltedWeight ν q a₀) - Real.log (tiltedWeight ν q (a₀ - 1)) ≤ 10 / (1 / Real.sqrt q)) :
    ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) * tiltedPMF M ν q (a₀ - u) ≤ 1800 * (1 / Real.sqrt q) := by
  set σ₀ := 1 / Real.sqrt q
  set w := tiltedPMF M ν q
  set Δ₀ := Real.log (tiltedWeight ν q a₀) - Real.log (tiltedWeight ν q (a₀ - 1))
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge : 18000 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 18000 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hq_le100 : q ≤ 1 / 100 := by linarith
  have hq_eq : q = 1 / σ₀ ^ 2 := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq0.le, one_div_one_div]
  have ha₀_pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by nlinarith
    exact_mod_cast this
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  have hΔ₀_nn : 0 ≤ Δ₀ := by
    dsimp only [Δ₀]; linarith [Real.log_le_log (tiltedWeight_pos hν q (a₀ - 1)) hmode_l]
  have hsub_ge : ∀ u : ℕ, u ≤ ⌊σ₀ / 10⌋₊ →
      (1 / 9 : ℝ) * tiltedWeight ν q a₀ ≤ tiltedWeight ν q (a₀ - u) := by
    intro u hu
    have hu_le : (u : ℝ) ≤ σ₀ / 10 := le_trans (Nat.cast_le.mpr hu) (Nat.floor_le (by positivity))
    have hu_lt_a₀ : 2 * u ≤ a₀ := by
      have : (2 : ℝ) * (u : ℝ) ≤ (a₀ : ℝ) := by nlinarith
      exact_mod_cast this
    have hstep : ∀ j : ℕ, j < u →
        -(Δ₀ + q * (j : ℝ) + 2 * (j : ℝ) / (a₀ : ℝ))
          ≤ Real.log (tiltedWeight ν q (a₀ - (j + 1))) - Real.log (tiltedWeight ν q (a₀ - j)) := by
      intro j hj
      have h1 := log_tiltedWeight_step hν q (a₀ - (j + 1))
      have h2 := log_tiltedWeight_step hν q (a₀ - 1)
      have hsub1 : a₀ - (j + 1) + 1 = a₀ - j := by omega
      have hsub2 : a₀ - 1 + 1 = a₀ := by omega
      rw [hsub1] at h1; rw [hsub2] at h2
      have hlog_rat : Real.log (a₀ : ℝ) - Real.log ((a₀ - j : ℕ) : ℝ) ≤ 2 * (j : ℝ) / (a₀ : ℝ) := by
        have hpos1 : (0 : ℝ) < ((a₀ - j : ℕ) : ℝ) := by
          have : 1 ≤ a₀ - j := by omega
          exact_mod_cast this
        rw [← Real.log_div (by positivity) (ne_of_gt hpos1)]
        have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < (a₀ : ℝ) / ((a₀ - j : ℕ) : ℝ))
        have hcast_sub : ((a₀ - j : ℕ) : ℝ) = (a₀ : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
        have hne_sub : (a₀ : ℝ) - (j : ℝ) ≠ 0 := by linarith
        have hrew : (a₀ : ℝ) / ((a₀ - j : ℕ) : ℝ) - 1 = (j : ℝ) / ((a₀ - j : ℕ) : ℝ) := by
          rw [hcast_sub]; field_simp [hne_sub]; ring
        have hhalf : (a₀ : ℝ) / 2 ≤ ((a₀ - j : ℕ) : ℝ) := by
          rw [hcast_sub]
          have : (2 : ℝ) * (j : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ a₀)
          linarith
        have hdiv : (j : ℝ) / ((a₀ - j : ℕ) : ℝ) ≤ (j : ℝ) / ((a₀ : ℝ) / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg j) (by positivity) hhalf
        have h2a : (j : ℝ) / ((a₀ : ℝ) / 2) = 2 * (j : ℝ) / (a₀ : ℝ) := by ring
        linarith
      have hc1 : ((a₀ - 1 : ℕ) : ℝ) = (a₀ : ℝ) - 1 := by rw [Nat.cast_sub ha₀_pos, Nat.cast_one]
      have hc2 : ((a₀ - (j + 1) : ℕ) : ℝ) = (a₀ : ℝ) - (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc1] at h2; rw [hc2] at h1
      dsimp only [Δ₀]; linarith
    have hlog_u : ∀ m : ℕ, m ≤ u →
        Real.log (tiltedWeight ν q a₀)
          - ((m : ℝ) * Δ₀ + (q / 2 + 1 / (a₀ : ℝ)) * (m : ℝ) * ((m : ℝ) - 1))
          ≤ Real.log (tiltedWeight ν q (a₀ - m)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hs := hstep m (by omega)
        have ihm := ih (by omega)
        have hstep_alg :
            (q / 2 + 1 / (a₀ : ℝ)) * ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1)
              - (q / 2 + 1 / (a₀ : ℝ)) * (m : ℝ) * ((m : ℝ) - 1)
              = q * (m : ℝ) + 2 * (m : ℝ) / (a₀ : ℝ) := by ring
        push_cast; linarith
    have hlu := hlog_u u le_rfl
    have harg : (u : ℝ) * Δ₀ + (q / 2 + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) - 1) ≤ 2 := by
      have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      have ht1 : (u : ℝ) * Δ₀ ≤ (σ₀ / 10) * (10 / σ₀) :=
        mul_le_mul hu_le hΔ hΔ₀_nn (by positivity)
      have ht1' : (σ₀ / 10) * (10 / σ₀) = 1 := by field_simp [ne_of_gt hσ₀_pos]
      have ht2 : q * (u : ℝ) * ((u : ℝ) - 1) ≤ q * σ₀ ^ 2 := by
        have : (u : ℝ) * ((u : ℝ) - 1) ≤ σ₀ ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this hq0.le; linarith
      have hqσ : q * σ₀ ^ 2 = 1 := by rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
      have h1a : 1 / (a₀ : ℝ) ≤ q / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h100 : 100 / q ≤ (a₀ : ℝ) := by
          have : 100 / q = 100 * σ₀ ^ 2 := by rw [hq_eq]; field_simp [ne_of_gt hσ₀_pos]
          rw [this]; exact ha₀_lo
        have := mul_le_mul_of_nonneg_left h100 hq0.le
        rw [mul_div_cancel₀ _ (ne_of_gt hq0)] at this; linarith
      have ht3 : (1 / (a₀ : ℝ)) * ((u : ℝ) * ((u : ℝ) - 1)) ≤ (q / 100) * σ₀ ^ 2 := by
        by_cases hu0 : u = 0
        · subst hu0; simp; positivity
        · have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu0
          have hnn : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) := by nlinarith
          exact mul_le_mul h1a (by nlinarith) hnn (by positivity)
      nlinarith
    have h9 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div]
      have he2 : Real.exp 2 ≤ 9 := by
        have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      exact inv_anti₀ (Real.exp_pos 2) he2
    have hexp := Real.exp_le_exp.mpr (show Real.log (tiltedWeight ν q a₀) + (-2)
        ≤ Real.log (tiltedWeight ν q (a₀ - u)) by linarith)
    rw [Real.exp_add, Real.exp_log (tiltedWeight_pos hν q a₀),
      Real.exp_log (tiltedWeight_pos hν q (a₀ - u))] at hexp
    nlinarith [tiltedWeight_pos hν q a₀]
  have hZ_lo_A : (σ₀ / 90) * tiltedWeight ν q a₀ ≤ tiltedZ M ν q := by
    let U := Finset.range (⌊σ₀ / 10⌋₊ + 1)
    have hsub : U.image (fun u => a₀ - u) ⊆ Finset.range (M + 1) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [Finset.mem_range]; omega
    have hinj : Set.InjOn (fun u => a₀ - u) (U : Set ℕ) := by
      intro u₁ h1 u₂ h2 heq
      have hu1 : u₁ ≤ a₀ := by
        have hle : u₁ ≤ ⌊σ₀ / 10⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp h1))
        have : (u₁ : ℝ) ≤ (a₀ : ℝ) := le_trans (Nat.cast_le.mpr hle)
          (le_trans (Nat.floor_le (by positivity)) (by nlinarith))
        exact_mod_cast this
      have hu2 : u₂ ≤ a₀ := by
        have hle : u₂ ≤ ⌊σ₀ / 10⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp h2))
        have : (u₂ : ℝ) ≤ (a₀ : ℝ) := le_trans (Nat.cast_le.mpr hle)
          (le_trans (Nat.floor_le (by positivity)) (by nlinarith))
        exact_mod_cast this
      dsimp only at heq; omega
    have hsum_ge : (U.card : ℝ) * ((1 / 9) * tiltedWeight ν q a₀) ≤ tiltedZ M ν q := by
      calc
        (U.card : ℝ) * ((1 / 9) * tiltedWeight ν q a₀)
            = ∑ _u ∈ U, ((1 / 9) * tiltedWeight ν q a₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ U, tiltedWeight ν q (a₀ - u) :=
              Finset.sum_le_sum fun u hu => hsub_ge u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
        _ = ∑ x ∈ U.image (fun u => a₀ - u), tiltedWeight ν q x := (Finset.sum_image hinj).symm
        _ ≤ tiltedZ M ν q := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => (tiltedWeight_pos hν q x).le
    have hcard : σ₀ / 10 ≤ (U.card : ℝ) := by
      dsimp only [U]; rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    nlinarith [tiltedWeight_pos hν q a₀]
  have hwa₀_hi : w a₀ ≤ 90 / σ₀ := by
    have hwa_eq : w a₀ = tiltedWeight ν q a₀ / tiltedZ M ν q := by simp [w, tiltedPMF, ha₀_le]
    rw [hwa_eq, div_le_div_iff₀ hZ_pos hσ₀_pos]; linarith
  have hsub_s : Finset.Icc 1 a₀ ⊆ Finset.range (a₀ + 1) := by
    intro u hu; simp only [Finset.mem_Icc] at hu; simp only [Finset.mem_range]; omega
  calc
    ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) * w (a₀ - u)
        ≤ ∑ u ∈ Finset.Icc 1 a₀, w a₀ * ((u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu2 : u ≤ a₀ := (Finset.mem_Icc.mp hu).2
          have hleM : a₀ - u ≤ M := by omega
          rw [show w (a₀ - u) = tiltedWeight ν q (a₀ - u) / tiltedZ M ν q by simp [w, tiltedPMF, hleM],
            show w a₀ = tiltedWeight ν q a₀ / tiltedZ M ν q by simp [w, tiltedPMF, ha₀_le]]
          have hle := tiltedWeight_sub_le hν hq0.le a₀ (fun _ => hmode_l) u hu2
          have hdiv := div_le_div_of_nonneg_right hle hZ_pos.le
          have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg u)
          calc (u : ℝ) * (tiltedWeight ν q (a₀ - u) / tiltedZ M ν q)
              ≤ (u : ℝ) * (tiltedWeight ν q a₀ * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) / tiltedZ M ν q) := hmul
            _ = tiltedWeight ν q a₀ / tiltedZ M ν q * ((u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) := by ring
    _ ≤ ∑ u ∈ Finset.range (a₀ + 1), w a₀ * ((u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun u _ _ =>
            mul_nonneg (tiltedPMF_nonneg M hν q a₀) (by positivity)
    _ = w a₀ * ∑ u ∈ Finset.range (a₀ + 1), (u : ℝ) * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := by
          rw [Finset.mul_sum]
    _ ≤ (90 / σ₀) * (20 * σ₀ ^ 2) :=
          mul_le_mul hwa₀_hi (gaussian_tail_moment_sums_le hq0 hq_le100 (a₀ + 1)).2.1
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 1800 * σ₀ := by field_simp [ne_of_gt hσ₀_pos]; ring

/-- Helper 2B: Case `10 / σ₀ < Δ₀` gives `∑_{u=1}^{a₀} u * w(a₀ - u) ≤ (1 / 5) * σ₀^2`. -/
theorem tilted_mode_left_tail_large_step {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / (18000 : ℝ) ^ 2)
    (ha₀_le : a₀ ≤ M) (_ha₀_pos : 1 ≤ a₀)
    (hΔ : 10 / (1 / Real.sqrt q) < Real.log (tiltedWeight ν q a₀) - Real.log (tiltedWeight ν q (a₀ - 1))) :
    ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) * tiltedPMF M ν q (a₀ - u) ≤ (1 / 5) * (1 / Real.sqrt q) ^ 2 := by
  set σ₀ := 1 / Real.sqrt q
  set w := tiltedPMF M ν q
  set Δ₀ := Real.log (tiltedWeight ν q a₀) - Real.log (tiltedWeight ν q (a₀ - 1))
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge : 18000 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 18000 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  have hwa₀_le1 : w a₀ ≤ 1 := by
    have hmem : a₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ha₀_le)
    calc w a₀ ≤ ∑ a ∈ Finset.range (M + 1), w a :=
          Finset.single_le_sum (fun a _ => tiltedPMF_nonneg M hν q a) hmem
      _ = 1 := tiltedPMF_sum_eq_one M hν q
  have hΔ_pos : 0 < Δ₀ := lt_trans (by positivity) hΔ
  have hstep_B : ∀ j : ℕ, j + 1 ≤ a₀ →
      Real.log (tiltedWeight ν q (a₀ - (j + 1))) - Real.log (tiltedWeight ν q (a₀ - j)) ≤ -Δ₀ := by
    intro j
    induction j with
    | zero => intro _; simp [Δ₀]
    | succ j ih =>
      intro hj
      have hlc := tiltedWeight_discrete_log_concave hν q (a := a₀ - (j + 1)) (by omega)
      have h1 : a₀ - (j + 1) + 1 = a₀ - j := by omega
      have h2 : a₀ - (j + 1) - 1 = a₀ - (j + 1 + 1) := by omega
      rw [h1, h2] at hlc
      have hlog_nn : 0 ≤ Real.log (1 + 1 / ((a₀ - (j + 1) : ℕ) : ℝ)) := by
        have hnn : (0 : ℝ) ≤ 1 / ((a₀ - (j + 1) : ℕ) : ℝ) := by positivity
        exact Real.log_nonneg (by linarith)
      have ih' := ih (by omega)
      linarith
  have hdecay : ∀ u : ℕ, u ≤ a₀ → w (a₀ - u) ≤ Real.exp (-Δ₀ * (u : ℝ)) := by
    intro u hu
    have hlog_u : ∀ m : ℕ, m ≤ a₀ →
        Real.log (tiltedWeight ν q (a₀ - m)) ≤ Real.log (tiltedWeight ν q a₀) - Δ₀ * (m : ℝ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hs := hstep_B m hm
        have ihm := ih (by omega)
        push_cast; linarith
    have hexp := Real.exp_le_exp.mpr (hlog_u u hu)
    rw [Real.exp_log (tiltedWeight_pos hν q (a₀ - u)), Real.exp_sub,
      Real.exp_log (tiltedWeight_pos hν q a₀)] at hexp
    have hleM : a₀ - u ≤ M := by omega
    rw [show w (a₀ - u) = tiltedWeight ν q (a₀ - u) / tiltedZ M ν q by simp [w, tiltedPMF, hleM]]
    have hdiv := div_le_div_of_nonneg_right hexp hZ_pos.le
    have hwa_eq : w a₀ = tiltedWeight ν q a₀ / tiltedZ M ν q := by simp [w, tiltedPMF, ha₀_le]
    have hrew : tiltedWeight ν q a₀ / Real.exp (Δ₀ * (u : ℝ)) / tiltedZ M ν q
        = w a₀ * Real.exp (-Δ₀ * (u : ℝ)) := by
      rw [hwa_eq, neg_mul, Real.exp_neg]; field_simp [ne_of_gt hZ_pos, ne_of_gt (Real.exp_pos _)]
    rw [hrew] at hdiv
    calc tiltedWeight ν q (a₀ - u) / tiltedZ M ν q
        ≤ w a₀ * Real.exp (-Δ₀ * (u : ℝ)) := hdiv
      _ ≤ 1 * Real.exp (-Δ₀ * (u : ℝ)) := mul_le_mul_of_nonneg_right hwa₀_le1 (Real.exp_pos _).le
      _ = Real.exp (-Δ₀ * (u : ℝ)) := one_mul _
  have hgeom_B : ∑ u ∈ Finset.range (a₀ + 1), Real.exp (-(Δ₀ / 2) * (u : ℝ)) ≤ 2 / Δ₀ + 1 := by
    set r := Real.exp (-(Δ₀ / 2))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsum_eq : ∑ u ∈ Finset.range (a₀ + 1), Real.exp (-(Δ₀ / 2) * (u : ℝ))
        = ∑ u ∈ Finset.range (a₀ + 1), r ^ u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hsum_eq, geom_sum_eq (ne_of_lt hr_lt1)]
    have h1mr : 0 < 1 - r := by linarith
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr_lt1)
    have hrew : (r ^ (a₀ + 1) - 1) / (r - 1) = (1 - r ^ (a₀ + 1)) / (1 - r) := by
      field_simp [hr1, ne_of_gt h1mr]; ring
    rw [hrew]
    have hle1 : (1 - r ^ (a₀ + 1)) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (a₀ + 1)]) h1mr.le
    have hden : (Δ₀ / 2) / (1 + Δ₀ / 2) ≤ 1 - r := by
      have hexp := Real.add_one_le_exp (Δ₀ / 2)
      have h1t_pos : 0 < 1 + Δ₀ / 2 := by linarith
      have hinv : r ≤ 1 / (1 + Δ₀ / 2) := by
        dsimp only [r]; rw [Real.exp_neg, one_div]; exact inv_anti₀ h1t_pos (by linarith)
      have h1 : 1 - 1 / (1 + Δ₀ / 2) = (Δ₀ / 2) / (1 + Δ₀ / 2) := by field_simp [ne_of_gt h1t_pos]; ring
      linarith
    have hinv_le : 1 / (1 - r) ≤ 1 / ((Δ₀ / 2) / (1 + Δ₀ / 2)) :=
      div_le_div_of_nonneg_left zero_le_one (div_pos (by positivity) (by linarith)) hden
    have hsimp : 1 / ((Δ₀ / 2) / (1 + Δ₀ / 2)) = 2 / Δ₀ + 1 := by field_simp [ne_of_gt hΔ_pos]
    linarith
  have hsub_s : Finset.Icc 1 a₀ ⊆ Finset.range (a₀ + 1) := by
    intro u hu; simp only [Finset.mem_Icc] at hu; simp only [Finset.mem_range]; omega
  have hsum_B : ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) * w (a₀ - u) ≤ 4 / Δ₀ ^ 2 + 2 / Δ₀ := by
    calc
      ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) * w (a₀ - u)
          ≤ ∑ u ∈ Finset.Icc 1 a₀, (2 / Δ₀) * Real.exp (-(Δ₀ / 2) * (u : ℝ)) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hdec_u := hdecay u (Finset.mem_Icc.mp hu).2
            have hexp_sp : Real.exp (-Δ₀ * (u : ℝ))
                = Real.exp (-(Δ₀ / 2 * (u : ℝ))) * Real.exp (-(Δ₀ / 2) * (u : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hu_exp : (u : ℝ) * Real.exp (-(Δ₀ / 2 * (u : ℝ))) ≤ 2 / Δ₀ := by
              have hlin : Δ₀ / 2 * (u : ℝ) ≤ Real.exp (Δ₀ / 2 * (u : ℝ)) := by
                linarith [Real.add_one_le_exp (Δ₀ / 2 * (u : ℝ))]
              have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(Δ₀ / 2 * (u : ℝ)))).le
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
              have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 / Δ₀)
              have hcan : 2 / Δ₀ * (Δ₀ / 2 * (u : ℝ) * Real.exp (-(Δ₀ / 2 * (u : ℝ))))
                  = (u : ℝ) * Real.exp (-(Δ₀ / 2 * (u : ℝ))) := by field_simp [ne_of_gt hΔ_pos]
              linarith
            calc
              (u : ℝ) * w (a₀ - u)
                  ≤ (u : ℝ) * Real.exp (-Δ₀ * (u : ℝ)) := mul_le_mul_of_nonneg_left hdec_u (Nat.cast_nonneg u)
              _ = ((u : ℝ) * Real.exp (-(Δ₀ / 2 * (u : ℝ)))) * Real.exp (-(Δ₀ / 2) * (u : ℝ)) := by
                    rw [hexp_sp]; ring
              _ ≤ (2 / Δ₀) * Real.exp (-(Δ₀ / 2) * (u : ℝ)) :=
                    mul_le_mul_of_nonneg_right hu_exp (Real.exp_pos _).le
      _ ≤ ∑ u ∈ Finset.range (a₀ + 1), (2 / Δ₀) * Real.exp (-(Δ₀ / 2) * (u : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ => by positivity
      _ = (2 / Δ₀) * ∑ u ∈ Finset.range (a₀ + 1), Real.exp (-(Δ₀ / 2) * (u : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ (2 / Δ₀) * (2 / Δ₀ + 1) := mul_le_mul_of_nonneg_left hgeom_B (by positivity)
      _ = 4 / Δ₀ ^ 2 + 2 / Δ₀ := by field_simp [ne_of_gt hΔ_pos]; ring
  have h1 : 1 / Δ₀ ≤ σ₀ / 10 := by
    rw [div_le_div_iff₀ hΔ_pos (by norm_num)]
    have := (div_lt_iff₀ hσ₀_pos).mp hΔ; linarith
  have h2 : 1 / Δ₀ ^ 2 ≤ σ₀ ^ 2 / 100 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    have h100 : (10 : ℝ) ^ 2 = 100 := by norm_num
    simpa [div_pow, h100] using this
  have hrew1 : 4 / Δ₀ ^ 2 = 4 * (1 / Δ₀ ^ 2) := by ring
  have hrew2 : 2 / Δ₀ = 2 * (1 / Δ₀) := by ring
  nlinarith

/-- **Non-Circular Interior Mode Guarantee for Mean-Matched `tiltedPMF M ν q`:**
Combines `tilted_mode_lower_of_mean`, `tilted_mode_left_tail_small_step`, and
`tilted_mode_left_tail_large_step` cleanly! -/
theorem tilted_mode_interior_of_mean {M a₀ : ℕ} {ν q : ℝ}
    (hν : 0 < ν) (hq0 : 0 < q) (hq1 : q ≤ 1 / (18000 : ℝ) ^ 2)
    (ha₀_le : a₀ ≤ M)
    (hinc : ∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
    (hdec : ∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
    (hs_lo : 200 * (1 / Real.sqrt q) ^ 2 ≤ finMean M (tiltedPMF M ν q))
    (hs_hi : finMean M (tiltedPMF M ν q) + (1 / 2) * (1 / Real.sqrt q) ^ 2 ≤ (M : ℝ)) :
    100 * (1 / Real.sqrt q) ^ 2 ≤ (a₀ : ℝ) ∧ a₀ + ⌊1 / Real.sqrt q⌋₊ + 1 ≤ M := by
  set σ₀ := 1 / Real.sqrt q
  set w := tiltedPMF M ν q
  set s := finMean M w
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_ge : 18000 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ hsqq_pos]
    have hsq : Real.sqrt q ≤ 1 / 18000 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have ha₀_lo : 100 * σ₀ ^ 2 ≤ (a₀ : ℝ) :=
    tilted_mode_lower_of_mean hν hq0 (by linarith) ha₀_le hdec hs_lo (by nlinarith)
  have ha₀_pos : 1 ≤ a₀ := by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by nlinarith
    exact_mod_cast this
  have hmode_l : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := by
    have h := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel ha₀_pos] at h
  have hrew_diff : s - (a₀ : ℝ) = ∑ a ∈ Finset.range (M + 1), ((a : ℝ) - (a₀ : ℝ)) * w a := by
    dsimp only [s, w]; unfold finMean
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, tiltedPMF_sum_eq_one M hν q, mul_one]
  have hpart : Finset.range (M + 1) = Finset.range a₀ ∪ Finset.Icc a₀ M := by
    ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range a₀) (Finset.Icc a₀ M) := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hright_nn : 0 ≤ ∑ a ∈ Finset.Icc a₀ M, ((a : ℝ) - (a₀ : ℝ)) * w a :=
    Finset.sum_nonneg fun a ha => mul_nonneg
      (by
        have hle : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        linarith)
      (tiltedPMF_nonneg M hν q a)
  have hleft_eq :
      -(∑ a ∈ Finset.range a₀, ((a : ℝ) - (a₀ : ℝ)) * w a)
        = ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) * w (a₀ - u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun a => a₀ - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
    · intro a₁ h1 a₂ h2 heq
      dsimp only at heq
      have h1' := Finset.mem_range.mp (Finset.mem_coe.mp h1)
      have h2' := Finset.mem_range.mp (Finset.mem_coe.mp h2)
      omega
    · intro u hu
      have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
      exact ⟨a₀ - u, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro a ha
      have ha' := Finset.mem_range.mp ha
      have hsub : a₀ - (a₀ - a) = a := by omega
      rw [hsub, Nat.cast_sub ha'.le]; ring
  have has_le_sum : (a₀ : ℝ) - s ≤ ∑ u ∈ Finset.Icc 1 a₀, (u : ℝ) * w (a₀ - u) := by
    rw [hpart, Finset.sum_union hdisj] at hrew_diff; linarith
  have ha₀_sub_s : (a₀ : ℝ) - s ≤ (1 / 5) * σ₀ ^ 2 := by
    by_cases hΔ : Real.log (tiltedWeight ν q a₀) - Real.log (tiltedWeight ν q (a₀ - 1)) ≤ 10 / σ₀
    · have hA := tilted_mode_left_tail_small_step hν hq0 hq1 ha₀_le ha₀_lo hmode_l hΔ
      nlinarith
    · push Not at hΔ
      have hB := tilted_mode_left_tail_large_step hν hq0 hq1 ha₀_le ha₀_pos hΔ
      linarith
  refine ⟨ha₀_lo, ?_⟩
  have hfl : (⌊σ₀⌋₊ : ℝ) ≤ σ₀ := Nat.floor_le hσ₀_pos.le
  have hreal : (a₀ : ℝ) + (⌊σ₀⌋₊ : ℝ) + 1 ≤ (M : ℝ) := by nlinarith
  exact_mod_cast hreal

/-- **Sharp `q * α_+ / 2` Balance Equation (for EVERY `c > 0`):**
Eventually `|q * α_+ / 2 - (ln n - ln α_+ + 1)| ≤ (2 * c + 10) / ln n`. -/
theorem alphaPlus_log_balance_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let q := -Real.log (1 - p)
      let a := alphaPlus c n
      |q * (a : ℝ) / 2 - (Real.log (n : ℝ) - Real.log (a : ℝ) + 1)|
        ≤ (2 * c + 10) / Real.log (n : ℝ) := by
  have hlog_top := tendsto_log_nat_atTop
  have hα_asymp := alphaPlus_asymptotics_eventually hc
  have hα_spec := alphaPlus_spec_eventually hc
  have hα_le_n := alphaPlus_exp_le_n_eventually hc
  have hlog_pow2 := tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [Filter.eventually_ge_atTop (1000 : ℕ),
    hlog_top.eventually (Filter.eventually_ge_atTop (1000 * c + 1000)),
    hlog_pow2.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c / (10 : ℝ) ^ 100)),
    hα_asymp, hα_spec, hα_le_n]
    with n hn1000 hlog_ge_c hpow_small hα_as hα_sp hα_En
  set p := c / Real.log (n : ℝ)
  set q := -Real.log (1 - p)
  set a := alphaPlus c n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp_pos : 0 < p := div_pos hc hlog_pos
  have hp_le_half : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_le_half]
  have hq_le_2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_le_half]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have ha_ge2 : 2 ≤ a := hα_as.2.2.1
  have h2a_le_n : 2 * a ≤ n := hα_as.2.2.2.1
  have ha_lo : (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (a : ℝ) := hα_as.2.2.2.2.2.2.1
  have ha_hi : (a : ℝ) ≤ (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := hα_as.2.2.2.2.2.2.2.1
  have ha_pos : 1 ≤ a := by omega
  have ha_le_n : a ≤ n := by omega
  have ha_pos_r : (0 : ℝ) < (a : ℝ) := by positivity
  have hEa_eq : gnpExp n p (fun G => (indepSetCount G a : ℝ))
      = (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) := gnpExp_indepSetCount n a p
  have hlog_Ea_hi : Real.log (gnpExp n p (fun G => (indepSetCount G a : ℝ))) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by rw [hEa_eq]; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ha_le_n)) (pow_pos h1p_pos _)) hα_En
  have hω_le : omegaSeq c n ≤ Real.log (Real.log (n : ℝ)) := omegaSeq_le_log_log c n
  have hω_pos : 0 < omegaSeq c n := by
    unfold omegaSeq
    refine lt_min (Real.log_pos (by linarith)) ?_
    exact Real.rpow_pos_of_pos hp_pos _
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hlog_Ea_lo : -Real.log (Real.log (n : ℝ)) ≤ Real.log (gnpExp n p (fun G => (indepSetCount G a : ℝ))) := by
    have h1 := Real.log_le_log (inv_pos.mpr hω_pos) hα_sp.2.1
    rw [Real.log_inv] at h1
    have h2 := Real.log_le_log hω_pos (le_trans hω_le hll_le)
    linarith
  have hlog_Ea_eq : Real.log (gnpExp n p (fun G => (indepSetCount G a : ℝ)))
      = Real.log (n.choose a : ℝ) - q * ((a : ℝ) * ((a : ℝ) - 1) / 2) := by
    rw [hEa_eq, Real.log_mul (ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos ha_le_n))) (ne_of_gt (pow_pos h1p_pos _)),
      Real.log_pow, choose_two_cast]; dsimp only [q]; ring
  have hch_hi := log_choose_le_stirling ha_pos ha_le_n
  have hch_lo_raw := le_log_choose_robbins ha_pos (by omega : a < n)
  have hlog_na_ge : Real.log (n : ℝ) - 2 * (a : ℝ) / (n : ℝ) ≤ Real.log ((n - a : ℕ) : ℝ) := by
    have hrew : ((n - a : ℕ) : ℝ) = (n : ℝ) * (1 - (a : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_sub ha_le_n]; field_simp [ne_of_gt hn_pos]
    have hdiv_le : (a : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]; have : (2 : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2a_le_n
      linarith
    have h1m_pos : 0 < 1 - (a : ℝ) / (n : ℝ) := by linarith
    rw [hrew, Real.log_mul (ne_of_gt hn_pos) (ne_of_gt h1m_pos)]
    have hq1 := le_log_one_sub_quad (by positivity : 0 ≤ (a : ℝ) / (n : ℝ)) hdiv_le
    have hsq : ((a : ℝ) / (n : ℝ)) ^ 2 ≤ (a : ℝ) / (n : ℝ) := by nlinarith [div_nonneg ha_pos_r.le hn_pos.le]
    have h2eq : 2 * (a : ℝ) / (n : ℝ) = 2 * ((a : ℝ) / (n : ℝ)) := by ring
    linarith
  have hch_lo : (a : ℝ) * (Real.log (n : ℝ) - Real.log (a : ℝ) + 1)
      - 2 * (a : ℝ) ^ 2 / (n : ℝ) - Real.log (2 * Real.pi * (a : ℝ)) / 2 - 1 / (12 * (a : ℝ))
      ≤ Real.log (n.choose a : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_na_ge ha_pos_r.le
    have hring : (a : ℝ) * (Real.log (n : ℝ) - 2 * (a : ℝ) / (n : ℝ))
        = (a : ℝ) * Real.log (n : ℝ) - 2 * (a : ℝ) ^ 2 / (n : ℝ) := by ring
    linarith
  have hub : q * (a : ℝ) / 2 - (Real.log (n : ℝ) - Real.log (a : ℝ) + 1) ≤ (2 * c + 10) / Real.log (n : ℝ) := by
    have hsq_nn : 0 ≤ Real.log (2 * Real.pi * (a : ℝ)) / 2 := by
      have : (1 : ℝ) ≤ 2 * Real.pi * (a : ℝ) := by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
        nlinarith [Real.pi_gt_three]
      exact div_nonneg (Real.log_nonneg this) zero_le_two
    have h1 : (a : ℝ) * (q * (a : ℝ) / 2 - (Real.log (n : ℝ) - Real.log (a : ℝ) + 1))
        ≤ q * (a : ℝ) / 2 + Real.log (Real.log (n : ℝ)) := by linarith
    have h2 : q * (a : ℝ) / 2 + Real.log (Real.log (n : ℝ)) ≤ (a : ℝ) * ((2 * c + 10) / Real.log (n : ℝ)) := by
      have hq_a : q * (a : ℝ) / 2 ≤ (c / Real.log (n : ℝ)) * (a : ℝ) := by
        have := mul_le_mul_of_nonneg_right hq_le_2p ha_pos_r.le; dsimp only [p] at this; linarith
      have hll_a : Real.log (Real.log (n : ℝ)) ≤ (a : ℝ) * (c / Real.log (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right ha_lo (by positivity : (0 : ℝ) ≤ c / Real.log (n : ℝ))
        have hcan : (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 * (c / Real.log (n : ℝ)) = 1.5 * Real.log (n : ℝ) := by
          field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
        linarith
      have hrew : (a : ℝ) * ((2 * c + 10) / Real.log (n : ℝ))
          = (c / Real.log (n : ℝ)) * (a : ℝ) + (a : ℝ) * (c / Real.log (n : ℝ)) + 10 * (a : ℝ) / Real.log (n : ℝ) := by ring
      have hnn : 0 ≤ 10 * (a : ℝ) / Real.log (n : ℝ) := by positivity
      linarith
    exact (mul_le_mul_iff_right₀ ha_pos_r).mp (le_trans h1 h2)
  have hlb : -((2 * c + 10) / Real.log (n : ℝ)) ≤ q * (a : ℝ) / 2 - (Real.log (n : ℝ) - Real.log (a : ℝ) + 1) := by
    have ha_sq_n : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
      have hrew : (a : ℝ) ^ 2 / (n : ℝ) = ((a : ℝ) / Real.sqrt (n : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
      have hn_half : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
      have hps : (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) < c / (10 : ℝ) ^ 100 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hpow_small
        rwa [hn_half] at hpow_small
      have ha_div : (a : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
        have h1 := div_le_div_of_nonneg_right ha_hi (Real.sqrt_pos.mpr hn_pos).le
        have h2 : (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)
            = (2.2 / c) * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) := by ring
        have h3 := mul_le_mul_of_nonneg_left hps.le (by positivity : (0 : ℝ) ≤ 2.2 / c)
        have h4 : (2.2 : ℝ) / c * (c / (10 : ℝ) ^ 100) = 2.2 / (10 : ℝ) ^ 100 := by field_simp [ne_of_gt hc]
        linarith [show (2.2 : ℝ) / (10 : ℝ) ^ 100 ≤ 1 / 2 by norm_num]
      have hsq := pow_le_pow_left₀ (by positivity) ha_div 2
      rw [mul_div_assoc, hrew]; nlinarith only [hsq]
    have hlog_pi : Real.log (2 * Real.pi * (a : ℝ)) / 2 ≤ Real.log (n : ℝ) := by
      have h1 : 2 * Real.pi * (a : ℝ) ≤ 8 * (n : ℝ) := by
        have hle : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_le_n
        nlinarith only [Real.pi_lt_four, hle, ha_pos_r]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at h2
      have hlog8 : Real.log 8 ≤ 4 := by
        have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
        rw [h8, Real.log_pow]
        have h2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast; linarith
      linarith
    have h12 : 1 / (12 * (a : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      rw [div_le_one (by positivity)]; linarith
    have h1 : (a : ℝ) * (Real.log (n : ℝ) - Real.log (a : ℝ) + 1 - q * (a : ℝ) / 2)
        ≤ 2 * Real.log (n : ℝ) + 2 := by
      have hqa_nn : 0 ≤ q * (a : ℝ) / 2 := by positivity
      linarith
    have h2 : 2 * Real.log (n : ℝ) + 2 ≤ (a : ℝ) * ((2 * c + 10) / Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right ha_lo (by positivity : (0 : ℝ) ≤ (2 * c) / Real.log (n : ℝ))
      have hcan : (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 * ((2 * c) / Real.log (n : ℝ)) = 3 * Real.log (n : ℝ) := by
        field_simp [ne_of_gt hc, ne_of_gt hlog_pos]; ring
      have hnn : 0 ≤ (a : ℝ) * (10 / Real.log (n : ℝ)) := by positivity
      have hsplit : (a : ℝ) * ((2 * c + 10) / Real.log (n : ℝ))
          = (a : ℝ) * ((2 * c) / Real.log (n : ℝ)) + (a : ℝ) * (10 / Real.log (n : ℝ)) := by ring
      linarith
    have hdiv := (mul_le_mul_iff_right₀ ha_pos_r).mp (le_trans h1 h2)
    linarith
  exact abs_le.mpr ⟨hlb, hub⟩

/-- Pointwise helper proving `K_trunc_gnp c n ≤ ⌈n / s_lo⌉₊` via `Z_trunc_gnp_ge_equitable`. -/
theorem K_trunc_gnp_le_ceil_helper {c : ℝ} {n : ℕ} (hc : 0 < c) (hn1000 : 1000 ≤ n)
    (hlog_ge_c : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hq_small : -Real.log (1 - c / Real.log (n : ℝ)) ≤ 1 / (18000 : ℝ) ^ 2)
    (ha_pos : 1 ≤ alphaPlus c n) (ha_le_n : alphaPlus c n ≤ n)
    (ha_lo : (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (alphaPlus c n : ℝ))
    (hqa_ub : (-Real.log (1 - c / Real.log (n : ℝ))) * (alphaPlus c n : ℝ) / 2
      - (Real.log (n : ℝ) - Real.log (alphaPlus c n : ℝ) + 1) ≤ (2 * c + 10) / Real.log (n : ℝ)) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    let s_lo := (alphaPlus c n : ℝ) - (2 / q) * (1 + (8 * c + 25) / Real.log (n : ℝ))
    K_trunc_gnp c n ≤ ⌈(n : ℝ) / s_lo⌉₊ := by
  intro q s_lo
  set p := c / Real.log (n : ℝ)
  set a := alphaPlus c n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp_pos : 0 < p := div_pos hc hlog_pos
  have hp_le_half : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_le_half]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_le_2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_le_half]
  have hk₂_spec := K_trunc_gnp_spec (by omega : 1 ≤ n) ha_pos hp_pos.le (by linarith)
  have h2q_le : 2 / q ≤ (2 : ℝ) / c * Real.log (n : ℝ) := by
    calc 2 / q ≤ 2 / (c / Real.log (n : ℝ)) := div_le_div_of_nonneg_left zero_le_two hp_pos hq_lo
      _ = 2 / c * Real.log (n : ℝ) := by field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
  have hfac_le2 : 1 + (8 * c + 25) / Real.log (n : ℝ) ≤ 2 := by
    have : (8 * c + 25) / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlog_pos]; linarith
    linarith
  have hsub_le4 : (2 / q) * (1 + (8 * c + 25) / Real.log (n : ℝ)) ≤ (4 / c) * Real.log (n : ℝ) := by
    have h1 := mul_le_mul h2q_le hfac_le2 (by positivity) (by positivity)
    have h2 : (2 : ℝ) / c * Real.log (n : ℝ) * 2 = (4 / c) * Real.log (n : ℝ) := by ring
    linarith
  have hs_lo_ge : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s_lo := by
    have h4 : (4 / c) * Real.log (n : ℝ) ≤ (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
      have h2 : (4 : ℝ) * Real.log (n : ℝ) ≤ 0.1 * (Real.log (n : ℝ)) ^ 2 := by
        nlinarith only [hlog_ge_c, hc]
      have h3 := div_le_div_of_nonneg_right h2 hc.le
      calc (4 / c) * Real.log (n : ℝ) = (4 * Real.log (n : ℝ)) / c := by ring
        _ ≤ (0.1 * (Real.log (n : ℝ)) ^ 2) / c := h3
        _ = (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by ring
    have h14 : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
        = (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by ring
    dsimp only [s_lo]; linarith
  have h14_ge1 : (1 : ℝ) ≤ (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
    have h1000 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
    have hrew : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.4 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
    rw [hrew]; nlinarith only [h1000, hlog_ge_c, hc]
  have hs_lo_pos : 0 < s_lo := lt_of_lt_of_le (by positivity) hs_lo_ge
  have hs_lo_lt_a : s_lo ≤ (a : ℝ) - 2 := by
    have h2q_ge : 2 ≤ 2 / q := by
      have : q ≤ 1 := le_trans hq_small (by norm_num)
      rw [le_div_iff₀ hq_pos]; linarith
    have hfac_ge : 1 ≤ 1 + (8 * c + 25) / Real.log (n : ℝ) := by
      have : 0 ≤ (8 * c + 25) / Real.log (n : ℝ) := by positivity
      linarith
    dsimp only [s_lo]; nlinarith only [h2q_ge, hfac_ge]
  set k_hi := ⌈(n : ℝ) / s_lo⌉₊
  have hk_hi_pos : 1 ≤ k_hi := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.ceil_eq_zero.mp h0; linarith [div_pos hn_pos hs_lo_pos])
  have hk_hi_le_n : k_hi ≤ n := by
    dsimp only [k_hi]; rw [Nat.ceil_le]; exact div_le_self hn_pos.le (by linarith)
  have hs_hi_le : (n : ℝ) / (k_hi : ℝ) ≤ s_lo := by
    rw [div_le_iff₀ (by positivity)]
    have hle := Nat.le_ceil ((n : ℝ) / s_lo)
    have hmul := mul_le_mul_of_nonneg_right hle hs_lo_pos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hs_lo_pos)] at hmul
    linarith
  have hk_hi_div_le : n / k_hi + 1 ≤ a := by
    have h1 : ((n / k_hi : ℕ) : ℝ) ≤ (n : ℝ) / (k_hi : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n k_hi
    have h2 : ((n / k_hi + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hZ_ge : 1 ≤ Z_trunc_gnp n k_hi a p := by
    have hlb := Z_trunc_gnp_ge_equitable (by omega) hk_hi_pos hk_hi_le_n hk_hi_div_le hp_pos.le (by linarith : p < 1)
    refine le_trans ?_ hlb
    refine Real.one_le_exp ?_
    set s' := (n : ℝ) / (k_hi : ℝ)
    have hs'_pos : 0 < s' := by positivity
    have hk_hi_le_2 : (k_hi : ℝ) ≤ 2 * (n : ℝ) / s_lo := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / s_lo)
      have hge1 : 1 ≤ (n : ℝ) / s_lo := by
        rw [le_div_iff₀ hs_lo_pos]; linarith [show (a : ℝ) ≤ (n : ℝ) by exact_mod_cast ha_le_n]
      have h2eq : (n : ℝ) / s_lo + (n : ℝ) / s_lo = 2 * (n : ℝ) / s_lo := by ring
      linarith
    have hs'_ge_half : s_lo / 2 ≤ s' := by
      dsimp only [s']; rw [div_le_div_iff₀ two_pos (by positivity)]
      have := mul_le_mul_of_nonneg_right hk_hi_le_2 hs_lo_pos.le
      rw [div_mul_cancel₀ _ (ne_of_gt hs_lo_pos)] at this; linarith
    have hlog_k_eq : Real.log (k_hi : ℝ) = Real.log (n : ℝ) - Real.log s' := by
      dsimp only [s']; rw [Real.log_div (ne_of_gt hn_pos) (by positivity)]; ring
    have hlog_s'_le : Real.log s' ≤ Real.log (a : ℝ) :=
      Real.log_le_log hs'_pos (le_trans hs_hi_le (by linarith))
    have hq_s'_le : q * s' / 2 ≤ q * s_lo / 2 := by
      have := mul_le_mul_of_nonneg_left hs_hi_le hq_pos.le; linarith
    have hq_slo : q * s_lo / 2 = q * (a : ℝ) / 2 - 1 - (8 * c + 25) / Real.log (n : ℝ) := by
      dsimp only [s_lo]; field_simp [ne_of_gt hq_pos]; ring
    have hgap_ge : (6 * c + 15) / Real.log (n : ℝ) ≤ Real.log (k_hi : ℝ) - q * s' / 2 := by
      have : (6 * c + 15) / Real.log (n : ℝ) = (8 * c + 25) / Real.log (n : ℝ) - (2 * c + 10) / Real.log (n : ℝ) := by ring
      linarith
    have hq_half_le : q / 2 ≤ c / Real.log (n : ℝ) := by dsimp only [p] at hq_le_2p; linarith
    have hterm_k : (k_hi : ℝ) * (2 * Real.log (n : ℝ) + 5) ≤ (n : ℝ) * (4 * c / Real.log (n : ℝ)) := by
      have h1 : (k_hi : ℝ) = (n : ℝ) / s' := by dsimp only [s']; field_simp [ne_of_gt hs'_pos]
      rw [h1]
      have h2 : (2 * Real.log (n : ℝ) + 5) / s' ≤ 4 * c / Real.log (n : ℝ) := by
        rw [div_le_div_iff₀ hs'_pos hlog_pos]
        have h07 : (0.7 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = ((1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2) / 2 := by ring
        have h3 : (0.7 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s' := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * c)
        have hcan : 4 * c * ((0.7 : ℝ) / c * (Real.log (n : ℝ)) ^ 2) = 2.8 * (Real.log (n : ℝ)) ^ 2 := by
          field_simp [ne_of_gt hc]; ring
        have hquad : (2 * Real.log (n : ℝ) + 5) * Real.log (n : ℝ) ≤ 2.8 * (Real.log (n : ℝ)) ^ 2 := by
          nlinarith only [hlog_ge_c, hc]
        linarith
      calc (n : ℝ) / s' * (2 * Real.log (n : ℝ) + 5) = (n : ℝ) * ((2 * Real.log (n : ℝ) + 5) / s') := by ring
        _ ≤ (n : ℝ) * (4 * c / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h2 hn_pos.le
    have hrew_lhs : (n : ℝ) * (Real.log (k_hi : ℝ) - q * (s' + 1) / 2)
        = (n : ℝ) * (Real.log (k_hi : ℝ) - q * s' / 2 - q / 2) := by ring
    have hdiff : (n : ℝ) * ((c + 15) / Real.log (n : ℝ))
        ≤ (n : ℝ) * (Real.log (k_hi : ℝ) - q * s' / 2 - q / 2) - (k_hi : ℝ) * (2 * Real.log (n : ℝ) + 5) := by
      have h1 : (c + 15) / Real.log (n : ℝ) + c / Real.log (n : ℝ) + 4 * c / Real.log (n : ℝ)
          = (6 * c + 15) / Real.log (n : ℝ) := by ring
      have h2 := mul_le_mul_of_nonneg_left (show (c + 15) / Real.log (n : ℝ) + 4 * c / Real.log (n : ℝ)
          ≤ Real.log (k_hi : ℝ) - q * s' / 2 - q / 2 by linarith) hn_pos.le
      have h3 : (n : ℝ) * ((c + 15) / Real.log (n : ℝ) + 4 * c / Real.log (n : ℝ))
          = (n : ℝ) * ((c + 15) / Real.log (n : ℝ)) + (n : ℝ) * (4 * c / Real.log (n : ℝ)) := by ring
      linarith
    have hpos_m : 0 ≤ (n : ℝ) * ((c + 15) / Real.log (n : ℝ)) := by positivity
    linarith
  by_contra hgt; push Not at hgt
  have := hk₂_spec.2.2 k_hi hk_hi_pos hgt
  linarith

/-- Pointwise helper giving balance and `α_+ - s` bounds for any `k` with `k₁ ≤ k ≤ k₂`. -/
theorem K_range_pointwise_bounds {c : ℝ} {n a k₁ k₂ k : ℕ} (hc : 0 < c)
    (hlog_ge_c : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hk₁_pos : 1 ≤ k₁) (hk₁_le : k₁ ≤ k) (hk_le : k ≤ k₂)
    (ha_pos : 1 ≤ a)
    (ha_lo : (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (a : ℝ))
    (ha_hi : (a : ℝ) ≤ (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2)
    (hqa_lb : -((2 * c + 10) / Real.log (n : ℝ))
      ≤ (-Real.log (1 - c / Real.log (n : ℝ))) * (a : ℝ) / 2 - (Real.log (n : ℝ) - Real.log (a : ℝ) + 1))
    (hjensen_k₁ : 0 ≤ Real.log (k₁ : ℝ)
      - (-Real.log (1 - c / Real.log (n : ℝ))) * ((n : ℝ) / (k₁ : ℝ) - 1) / 2)
    (hs₁_lt_a : (n : ℝ) / (k₁ : ℝ) ≤ (a : ℝ))
    (hs₂_ge : (a : ℝ) - (2 / (-Real.log (1 - c / Real.log (n : ℝ)))) * (1 + (8 * c + 25) / Real.log (n : ℝ)) - 1
      ≤ (n : ℝ) / (k₂ : ℝ)) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    let s := (n : ℝ) / (k : ℝ)
    (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s
      ∧ s ≤ (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
      ∧ |q * s / 2 - (Real.log (n : ℝ) - Real.log s)| ≤ (12 * c + 50) / Real.log (n : ℝ)
      ∧ (2 / q) * (1 - (15 * c + 60) / Real.log (n : ℝ)) ≤ (a : ℝ) - s
      ∧ (a : ℝ) - s ≤ (2 / q) * (1 + (15 * c + 60) / Real.log (n : ℝ)) := by
  intro q s
  set p := c / Real.log (n : ℝ)
  set s₁ := (n : ℝ) / (k₁ : ℝ)
  set s_lo := (a : ℝ) - (2 / q) * (1 + (8 * c + 25) / Real.log (n : ℝ))
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h; push Not at h
    have h0 : n = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg n)
    subst h0; simp at hlog_pos
  have hp_pos : 0 < p := div_pos hc hlog_pos
  have hp_le_half : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_le_half]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_le_2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_le_half]
  have hq_half_le : q / 2 ≤ c / Real.log (n : ℝ) := by dsimp only [p] at hq_le_2p; linarith
  have h2q_le : 2 / q ≤ (2 : ℝ) / c * Real.log (n : ℝ) := by
    calc 2 / q ≤ 2 / (c / Real.log (n : ℝ)) := div_le_div_of_nonneg_left zero_le_two hp_pos hq_lo
      _ = 2 / c * Real.log (n : ℝ) := by field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
  have hfac_le2 : 1 + (8 * c + 25) / Real.log (n : ℝ) ≤ 2 := by
    have : (8 * c + 25) / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlog_pos]; linarith
    linarith
  have hsub_le4 : (2 / q) * (1 + (8 * c + 25) / Real.log (n : ℝ)) ≤ (4 / c) * Real.log (n : ℝ) := by
    have h1 := mul_le_mul h2q_le hfac_le2 (by positivity) (by positivity)
    have h2 : (2 : ℝ) / c * Real.log (n : ℝ) * 2 = (4 / c) * Real.log (n : ℝ) := by ring
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁_pos hk₁_le)
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hs_le_s₁ : s ≤ s₁ := div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hk₁_pos) (by exact_mod_cast hk₁_le)
  have hs_ge_s₂ : (n : ℝ) / (k₂ : ℝ) ≤ s :=
    div_le_div_of_nonneg_left hn_pos.le hk_pos (by exact_mod_cast hk_le)
  have hs_ge_slo1 : s_lo - 1 ≤ s := le_trans hs₂_ge hs_ge_s₂
  have hs_le_a : s ≤ (a : ℝ) := le_trans hs_le_s₁ hs₁_lt_a
  have hlog_k₁ : Real.log (k₁ : ℝ) = Real.log (n : ℝ) - Real.log s₁ := by
    dsimp only [s₁]; rw [Real.log_div (ne_of_gt hn_pos) (Nat.cast_pos.mpr hk₁_pos).ne']; ring
  have hs_lo_14 : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have h41 : (4 / c) * Real.log (n : ℝ) + 1 ≤ (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
      have h1c : (1 : ℝ) ≤ (1 / c) * Real.log (n : ℝ) := by
        have h1000 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
        have hrew : (1 / c) * Real.log (n : ℝ) = Real.log (n : ℝ) / c := by ring
        linarith
      have h2 : (5 : ℝ) * Real.log (n : ℝ) ≤ 0.1 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog_ge_c, hc]
      have h3 := div_le_div_of_nonneg_right h2 hc.le
      have hrew1 : (5 * Real.log (n : ℝ)) / c = (5 / c) * Real.log (n : ℝ) := by ring
      have hrew2 : (0.1 * (Real.log (n : ℝ)) ^ 2) / c = (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by ring
      have h45 : (4 / c) * Real.log (n : ℝ) + (1 / c) * Real.log (n : ℝ) = (5 / c) * Real.log (n : ℝ) := by ring
      linarith
    have h14 : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
        = (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by ring
    dsimp only [s_lo] at hs_ge_slo1; linarith
  have hs_hi_22 : s ≤ (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := le_trans hs_le_a ha_hi
  have hlog_a_sub_s : Real.log (a : ℝ) - Real.log s ≤ 5 / Real.log (n : ℝ) := by
    rw [← Real.log_div (by positivity) (ne_of_gt hs_pos)]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (a : ℝ) / s)
    have h2 : (a : ℝ) / s - 1 = ((a : ℝ) - s) / s := by field_simp [ne_of_gt hs_pos]
    rw [h2] at h1
    have ha_sub_s : (a : ℝ) - s ≤ (4 / c) * Real.log (n : ℝ) + 1 := by
      dsimp only [s_lo] at hs_ge_slo1; linarith
    have hdiv : ((a : ℝ) - s) / s ≤ 5 / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ hs_pos hlog_pos]
      have h1_le : Real.log (n : ℝ) ≤ (1 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have h1000 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
        have hrew : (1 / c) * (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
        rw [hrew]; nlinarith only [h1000, hlog_pos]
      have hmul2 : ((a : ℝ) - s) * Real.log (n : ℝ) ≤ ((4 / c) * Real.log (n : ℝ) + 1) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right ha_sub_s hlog_pos.le
      have h5s : 5 * ((1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2) = (7 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
      have h41' : ((4 / c) * Real.log (n : ℝ) + 1) * Real.log (n : ℝ)
          = (4 / c) * (Real.log (n : ℝ)) ^ 2 + Real.log (n : ℝ) := by ring
      have h5_le : (4 / c) * (Real.log (n : ℝ)) ^ 2 + (1 / c) * (Real.log (n : ℝ)) ^ 2
          ≤ (7 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
        have : (7 / c) * (Real.log (n : ℝ)) ^ 2 - ((4 / c) * (Real.log (n : ℝ)) ^ 2 + (1 / c) * (Real.log (n : ℝ)) ^ 2)
            = 2 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
        linarith
      linarith
    linarith
  have hlog_s_le : Real.log s ≤ Real.log s₁ := Real.log_le_log hs_pos hs_le_s₁
  have hbal_ub : q * s / 2 - (Real.log (n : ℝ) - Real.log s) ≤ (12 * c + 50) / Real.log (n : ℝ) := by
    have hqs_le : q * s / 2 ≤ q * s₁ / 2 := by
      have := mul_le_mul_of_nonneg_left hs_le_s₁ hq_pos.le; linarith
    have h1 : q * s / 2 + Real.log s ≤ q * s₁ / 2 + Real.log s₁ := by linarith
    have h2 : q * s₁ / 2 + Real.log s₁ ≤ Real.log (n : ℝ) + q / 2 := by linarith
    have h3 : c / Real.log (n : ℝ) ≤ (12 * c + 50) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    linarith
  have hbal_lb : -((12 * c + 50) / Real.log (n : ℝ)) ≤ q * s / 2 - (Real.log (n : ℝ) - Real.log s) := by
    have hq_slo : q * s_lo / 2 = q * (a : ℝ) / 2 - 1 - (8 * c + 25) / Real.log (n : ℝ) := by
      dsimp only [s_lo]; field_simp [ne_of_gt hq_pos]; ring
    have hq_s_ge : q * (s_lo - 1) / 2 ≤ q * s / 2 := by
      have := mul_le_mul_of_nonneg_left hs_ge_slo1 hq_pos.le; linarith
    have hsum : (2 * c + 10) / Real.log (n : ℝ) + (8 * c + 25) / Real.log (n : ℝ)
        + c / Real.log (n : ℝ) + 5 / Real.log (n : ℝ) ≤ (12 * c + 50) / Real.log (n : ℝ) := by
      have h1 : (2 * c + 10) / Real.log (n : ℝ) + (8 * c + 25) / Real.log (n : ℝ)
          + c / Real.log (n : ℝ) + 5 / Real.log (n : ℝ) = (11 * c + 40) / Real.log (n : ℝ) := by ring
      rw [h1]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    linarith
  have hdiff_lo : (2 / q) * (1 - (15 * c + 60) / Real.log (n : ℝ)) ≤ (a : ℝ) - s := by
    have hq_diff : 1 - (15 * c + 60) / Real.log (n : ℝ) ≤ q * ((a : ℝ) - s) / 2 := by
      have h1 : (2 * c + 10) / Real.log (n : ℝ) + c / Real.log (n : ℝ) + 5 / Real.log (n : ℝ)
          ≤ (15 * c + 60) / Real.log (n : ℝ) := by
        have : (2 * c + 10) / Real.log (n : ℝ) + c / Real.log (n : ℝ) + 5 / Real.log (n : ℝ)
            = (3 * c + 15) / Real.log (n : ℝ) := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
      have hqs_le : q * s / 2 ≤ q * s₁ / 2 := by
        have := mul_le_mul_of_nonneg_left hs_le_s₁ hq_pos.le; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hq_diff (by positivity : (0 : ℝ) ≤ 2 / q)
    have hcan : (2 / q) * (q * ((a : ℝ) - s) / 2) = (a : ℝ) - s := by field_simp [ne_of_gt hq_pos]
    linarith
  have hdiff_hi : (a : ℝ) - s ≤ (2 / q) * (1 + (15 * c + 60) / Real.log (n : ℝ)) := by
    have h1 : (a : ℝ) - s ≤ (2 / q) * (1 + (8 * c + 25) / Real.log (n : ℝ)) + 1 := by
      dsimp only [s_lo] at hs_ge_slo1; linarith
    have h2 : 1 ≤ (2 / q) * (c / Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hq_half_le (by positivity : (0 : ℝ) ≤ 2 / q)
      have hcan : (2 / q) * (q / 2) = 1 := by field_simp [ne_of_gt hq_pos]
      linarith
    have h4 : (8 * c + 25) / Real.log (n : ℝ) + c / Real.log (n : ℝ)
        ≤ (15 * c + 60) / Real.log (n : ℝ) := by
      have : (8 * c + 25) / Real.log (n : ℝ) + c / Real.log (n : ℝ)
          = (9 * c + 25) / Real.log (n : ℝ) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    have hmul := mul_le_mul_of_nonneg_left (show 1 + (8 * c + 25) / Real.log (n : ℝ) + c / Real.log (n : ℝ)
        ≤ 1 + (15 * c + 60) / Real.log (n : ℝ) by linarith) (by positivity : (0 : ℝ) ≤ 2 / q)
    linarith
  exact ⟨hs_lo_14, hs_hi_22, abs_le.mpr ⟨hbal_lb, hbal_ub⟩, hdiff_lo, hdiff_hi⟩

/-- **Unified Threshold Asymptotics for `K_all_gnp` and `K_trunc_gnp` (for EVERY `c > 0`):**
Pins down BOTH `K_all_gnp c n` and `K_trunc_gnp c n` (and every `k` between them) to
`|q * s / 2 - (ln n - ln s)| ≤ (12 * c + 50) / ln n` and
`alphaPlus c n - s = (2 / q) * (1 + O(1 / ln n))`. -/
theorem K_thresholds_asymptotics_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let q := -Real.log (1 - p)
      let k₁ := K_all_gnp c n
      let k₂ := K_trunc_gnp c n
      0 < p ∧ p ≤ 1 / 2 ∧ 0 < q ∧ q ≤ 1 / (18000 : ℝ) ^ 2
      ∧ (10 : ℕ) ^ 96 ≤ k₁
      ∧ k₁ ≤ k₂
      ∧ k₂ ≤ n
      ∧ (∀ k : ℕ, k₁ ≤ k → k ≤ k₂ →
          let s := (n : ℝ) / (k : ℝ)
          |q * s / 2 - (Real.log (n : ℝ) - Real.log s)| ≤ (12 * c + 50) / Real.log (n : ℝ))
      ∧ (∀ k : ℕ, k₁ ≤ k → k ≤ k₂ →
          let s := (n : ℝ) / (k : ℝ)
          (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s
            ∧ s ≤ (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
            ∧ (2 / q) * (1 - (15 * c + 60) / Real.log (n : ℝ)) ≤ (alphaPlus c n : ℝ) - s
            ∧ (alphaPlus c n : ℝ) - s ≤ (2 / q) * (1 + (15 * c + 60) / Real.log (n : ℝ))) := by
  have hlog_top := tendsto_log_nat_atTop
  have hα_asymp := alphaPlus_asymptotics_eventually hc
  have hα_bal := alphaPlus_log_balance_eventually hc
  have hlog_pow2 := tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [Filter.eventually_ge_atTop (1000 : ℕ),
    hlog_top.eventually (Filter.eventually_ge_atTop (max (1000 * c + 1000) ((18000 : ℝ) ^ 2 * (2 * c) + 100))),
    hlog_pow2.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c / (10 : ℝ) ^ 100)),
    hα_asymp, hα_bal]
    with n hn1000 hlog_big hpow_small hα_as hqa_half
  set p := c / Real.log (n : ℝ)
  set q := -Real.log (1 - p)
  set a := alphaPlus c n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge_c : 1000 * c + 1000 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlog_ge_q : (18000 : ℝ) ^ 2 * (2 * c) + 100 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_big
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp_pos : 0 < p := div_pos hc hlog_pos
  have hp_le_half : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
  have hp_le_1 : p ≤ 1 := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_le_half]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_le_2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_le_half]
  have hq_small : q ≤ 1 / (18000 : ℝ) ^ 2 := by
    refine le_trans hq_le_2p ?_
    dsimp only [p]; rw [mul_div_assoc', div_le_div_iff₀ hlog_pos (by positivity)]; linarith
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have ha_ge2 : 2 ≤ a := hα_as.2.2.1
  have h2a_le_n : 2 * a ≤ n := hα_as.2.2.2.1
  have ha_lo : (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (a : ℝ) := hα_as.2.2.2.2.2.2.1
  have ha_hi : (a : ℝ) ≤ (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := hα_as.2.2.2.2.2.2.2.1
  have ha_pos : 1 ≤ a := by omega
  have ha_le_n : a ≤ n := by omega
  set k₁ := K_all_gnp c n
  set k₂ := K_trunc_gnp c n
  have hk₁_spec := K_all_gnp_spec (by omega : 1 ≤ n) hp_pos.le hp_le_1
  have hk₂_spec := K_trunc_gnp_spec (by omega : 1 ≤ n) ha_pos hp_pos.le hp_le_1
  have hk₁_le_k₂ : k₁ ≤ k₂ := K_all_gnp_le_K_trunc_gnp (by omega) ha_pos hp_pos.le hp_le_1
  set s_lo := (a : ℝ) - (2 / q) * (1 + (8 * c + 25) / Real.log (n : ℝ))
  have h2q_le : 2 / q ≤ (2 : ℝ) / c * Real.log (n : ℝ) := by
    calc 2 / q ≤ 2 / (c / Real.log (n : ℝ)) := div_le_div_of_nonneg_left zero_le_two hp_pos hq_lo
      _ = 2 / c * Real.log (n : ℝ) := by field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
  have hfac_le2 : 1 + (8 * c + 25) / Real.log (n : ℝ) ≤ 2 := by
    have : (8 * c + 25) / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlog_pos]; linarith
    linarith
  have hsub_le4 : (2 / q) * (1 + (8 * c + 25) / Real.log (n : ℝ)) ≤ (4 / c) * Real.log (n : ℝ) := by
    have h1 := mul_le_mul h2q_le hfac_le2 (by positivity) (by positivity)
    have h2 : (2 : ℝ) / c * Real.log (n : ℝ) * 2 = (4 / c) * Real.log (n : ℝ) := by ring
    linarith
  have h14_ge1 : (1 : ℝ) ≤ (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
    have : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
    have hrew : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.4 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
    rw [hrew]; nlinarith
  have hs_lo_ge : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s_lo := by
    have h4 : (4 / c) * Real.log (n : ℝ) ≤ (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
      have h2 : (4 : ℝ) * Real.log (n : ℝ) ≤ 0.1 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have h3 := div_le_div_of_nonneg_right h2 hc.le
      calc (4 / c) * Real.log (n : ℝ) = (4 * Real.log (n : ℝ)) / c := by ring
        _ ≤ (0.1 * (Real.log (n : ℝ)) ^ 2) / c := h3
        _ = (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by ring
    have h14 : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = (1.5 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by ring
    dsimp only [s_lo]; linarith
  have hs_lo_pos : 0 < s_lo := lt_of_lt_of_le (by positivity) hs_lo_ge
  have hs_lo_lt_a : s_lo ≤ (a : ℝ) - 2 := by
    have h2q_ge : 2 ≤ 2 / q := by
      have : q ≤ 1 := le_trans hq_small (by norm_num)
      rw [le_div_iff₀ hq_pos]; linarith
    have hfac_ge : 1 ≤ 1 + (8 * c + 25) / Real.log (n : ℝ) := by
      have : 0 ≤ (8 * c + 25) / Real.log (n : ℝ) := by positivity
      linarith
    dsimp only [s_lo]; nlinarith
  set k_hi := ⌈(n : ℝ) / s_lo⌉₊
  have hk_hi_pos : 1 ≤ k_hi := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.ceil_eq_zero.mp h0; linarith [div_pos hn_pos hs_lo_pos])
  have hk_hi_le_n : k_hi ≤ n := by
    dsimp only [k_hi]; rw [Nat.ceil_le]
    exact div_le_self hn_pos.le (by linarith)
  have hk₂_le_khi : k₂ ≤ k_hi :=
    K_trunc_gnp_le_ceil_helper hc hn1000 hlog_ge_c hq_small ha_pos ha_le_n ha_lo (abs_le.mp hqa_half).2
  have hjensen_k₁ : 0 ≤ Real.log (k₁ : ℝ) - q * ((n : ℝ) / (k₁ : ℝ) - 1) / 2 := by
    have hj := Z_all_gnp_le_jensen (n := n) (k := k₁) hk₁_spec.1 hp_pos.le (by linarith : p < 1)
    have hge1 : 1 ≤ Real.exp ((n : ℝ) * (Real.log (k₁ : ℝ) - q * ((n : ℝ) / (k₁ : ℝ) - 1) / 2)) :=
      le_trans hk₁_spec.2.1 hj
    exact nonneg_of_mul_nonneg_right (Real.one_le_exp_iff.mp hge1) hn_pos
  set s₁ := (n : ℝ) / (k₁ : ℝ)
  have hs₁_pos : 0 < s₁ := div_pos hn_pos (Nat.cast_pos.mpr hk₁_spec.1)
  have hps : (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) < c / (10 : ℝ) ^ 100 := by
    have hn_half : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hpow_small
    rwa [hn_half] at hpow_small
  have ha_div_sq : (a : ℝ) / Real.sqrt (n : ℝ) ≤ 2.2 / (10 : ℝ) ^ 100 := by
    have h1' := div_le_div_of_nonneg_right ha_hi (Real.sqrt_pos.mpr hn_pos).le
    have h2' : (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)
        = (2.2 / c) * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) := by ring
    have h3' := mul_le_mul_of_nonneg_left hps.le (by positivity : (0 : ℝ) ≤ 2.2 / c)
    have h4' : (2.2 : ℝ) / c * (c / (10 : ℝ) ^ 100) = 2.2 / (10 : ℝ) ^ 100 := by field_simp [ne_of_gt hc]
    linarith
  have hs₁_ge_slo : s_lo - 1 ≤ (n : ℝ) / (k₂ : ℝ) := by
    have h1 : (n : ℝ) / (k_hi : ℝ) ≤ (n : ℝ) / (k₂ : ℝ) :=
      div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hk₂_spec.1) (by exact_mod_cast hk₂_le_khi)
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / s_lo)
    have ha_sq_n : (a : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hle_sq := (div_le_one (Real.sqrt_pos.mpr hn_pos)).mp (le_trans ha_div_sq (by norm_num))
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg a) hle_sq 2
      rwa [Real.sq_sqrt hn_pos.le] at hpow
    have hslo_sq : s_lo ^ 2 ≤ (n : ℝ) := by
      have hle_a : s_lo ≤ (a : ℝ) := by linarith
      have := pow_le_pow_left₀ hs_lo_pos.le hle_a 2
      linarith
    have h2 : s_lo - 1 ≤ (n : ℝ) / (k_hi : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : (s_lo - 1) * (k_hi : ℝ) ≤ (s_lo - 1) * ((n : ℝ) / s_lo + 1) :=
        mul_le_mul_of_nonneg_left hlt.le (by linarith)
      have hexp : (s_lo - 1) * ((n : ℝ) / s_lo + 1) = (n : ℝ) + s_lo - (n : ℝ) / s_lo - 1 := by
        field_simp [ne_of_gt hs_lo_pos]; ring
      have hdiv_ge : s_lo ≤ (n : ℝ) / s_lo := by
        rw [le_div_iff₀ hs_lo_pos]; simpa [sq] using hslo_sq
      linarith
    linarith
  have hs₁_lt_a : s₁ ≤ (a : ℝ) := by
    by_contra hgt; push Not at hgt
    have hlog_s₁_ge : Real.log (a : ℝ) ≤ Real.log s₁ := Real.log_le_log (by positivity) hgt.le
    have hq_s₁_ge : q * (a : ℝ) / 2 ≤ q * s₁ / 2 := by
      have := mul_le_mul_of_nonneg_left hgt.le hq_pos.le; linarith
    have hlog_k₁ : Real.log (k₁ : ℝ) = Real.log (n : ℝ) - Real.log s₁ := by
      dsimp only [s₁]; rw [Real.log_div (ne_of_gt hn_pos) (Nat.cast_pos.mpr hk₁_spec.1).ne']; ring
    have hqa_lb : -((2 * c + 10) / Real.log (n : ℝ))
        ≤ q * (a : ℝ) / 2 - (Real.log (n : ℝ) - Real.log (a : ℝ) + 1) := (abs_le.mp hqa_half).1
    have hq_half_le : q / 2 ≤ c / Real.log (n : ℝ) := by dsimp only [p] at hq_le_2p; linarith
    have hsmall : (3 * c + 10) / Real.log (n : ℝ) < 1 := by rw [div_lt_one hlog_pos]; linarith
    have hcomb : (2 * c + 10) / Real.log (n : ℝ) + c / Real.log (n : ℝ) = (3 * c + 10) / Real.log (n : ℝ) := by ring
    linarith
  have hk₁_big : (10 : ℕ) ^ 96 ≤ k₁ := by
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt zero_le_one hn_pos.le]; exact_mod_cast (by omega : 1 ≤ n)
    have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hms := Real.mul_self_sqrt hn_pos.le
      nlinarith only [hsq_ge1, hms]
    have ha_div : (a : ℝ) / (n : ℝ) ≤ 2.2 / (10 : ℝ) ^ 100 :=
      le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg a) (Real.sqrt_pos.mpr hn_pos) hsq_le_n) ha_div_sq
    have hk₁_ge_na : (n : ℝ) / (a : ℝ) ≤ (k₁ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (n : ℝ) = s₁ * (k₁ : ℝ) := by
        dsimp only [s₁]; exact (div_mul_cancel₀ (n : ℝ) (Nat.cast_pos.mpr hk₁_spec.1).ne').symm
      have h2 := mul_le_mul_of_nonneg_right hs₁_lt_a (Nat.cast_nonneg k₁)
      linarith
    have hreal : (((10 : ℕ) ^ 96 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by
      have h1 : (10 : ℝ) ^ 100 / 2.2 ≤ (n : ℝ) / (a : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have := (div_le_iff₀ hn_pos).mp ha_div; linarith
      have h2 : (((10 : ℕ) ^ 96 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 100 / 2.2 := by push_cast; norm_num
      exact le_trans h2 (le_trans h1 hk₁_ge_na)
    exact_mod_cast hreal
  have hper_k := fun (k : ℕ) (hk_lo : k₁ ≤ k) (hk_hi' : k ≤ k₂) =>
    K_range_pointwise_bounds hc hlog_ge_c hk₁_spec.1 hk_lo hk_hi' ha_pos ha_lo ha_hi
      (abs_le.mp hqa_half).1 hjensen_k₁ hs₁_lt_a hs₁_ge_slo
  exact ⟨hp_pos, hp_le_half, hq_pos, hq_small, hk₁_big, hk₁_le_k₂, le_trans hk₂_le_khi hk_hi_le_n,
    fun k h1 h2 => (hper_k k h1 h2).2.2.1,
    fun k h1 h2 => ⟨(hper_k k h1 h2).1, (hper_k k h1 h2).2.1, (hper_k k h1 h2).2.2.2.1, (hper_k k h1 h2).2.2.2.2⟩⟩

/-! ### Part 2B: Offset-Stable Saddle-Point Package (`k = k_base + O(1)`) -/

/-- Standalone super-exponential high-frequency helper for `offset_k_asymptotics_eventually`. -/
private lemma sqrt_mul_inv_sqrt_mul_three_fourths_pow_le {q : ℝ} {m : ℕ}
    (_hq_pos : 0 < q) (hm_lo : (10 : ℕ) ^ 94 ≤ m) (h1q_le : 1 / q ≤ (m : ℝ)) :
    Real.sqrt (m : ℝ) * (1 / Real.sqrt q) * (3 / 4 : ℝ) ^ m ≤ 1 / 1600 := by
  have hm_r : (10 : ℝ) ^ 94 ≤ (m : ℝ) := by exact_mod_cast hm_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_r
  have hsq_le : Real.sqrt (m : ℝ) * (1 / Real.sqrt q) ≤ (m : ℝ) := by
    have h1 : 1 / Real.sqrt q ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt h1q_le
    calc Real.sqrt (m : ℝ) * (1 / Real.sqrt q)
        ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hpow_le : (3 / 4 : ℝ) ^ m ≤ 384 / (m : ℝ) ^ 3 := by
    have h43 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hlog := le_log_one_add_quad (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hrew : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
      rw [hrew] at hlog
      have h14 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by linarith
      have hexp := Real.exp_le_exp.mpr h14
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at hexp
    have hexp_le : Real.exp ((m : ℝ) / 4) ≤ (4 / 3 : ℝ) ^ m := by
      have h1 : Real.exp ((m : ℝ) / 4) = (Real.exp (1 / 4 : ℝ)) ^ m := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [h1]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h43 m
    have hpoly : ((m : ℝ) / 4) ^ 3 / 6 ≤ Real.exp ((m : ℝ) / 4) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 4) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hnn1 : 0 ≤ (m : ℝ) / 4 := by positivity
      have hnn2 : 0 ≤ ((m : ℝ) / 4) ^ 2 / 2 := by positivity
      linarith
    have h384 : (m : ℝ) ^ 3 / 384 ≤ (4 / 3 : ℝ) ^ m := by
      have hrew : ((m : ℝ) / 4) ^ 3 / 6 = (m : ℝ) ^ 3 / 384 := by ring
      linarith
    have hinv : (3 / 4 : ℝ) ^ m = ((4 / 3 : ℝ) ^ m)⁻¹ := by
      rw [← inv_pow]; congr 1; norm_num
    rw [hinv]
    have hle := inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 3 / 384) h384
    have hsimp : ((m : ℝ) ^ 3 / 384)⁻¹ = 384 / (m : ℝ) ^ 3 := by
      field_simp [ne_of_gt hm_pos]
    exact hsimp ▸ hle
  calc
    Real.sqrt (m : ℝ) * (1 / Real.sqrt q) * (3 / 4 : ℝ) ^ m
        ≤ (m : ℝ) * (384 / (m : ℝ) ^ 3) :=
          mul_le_mul hsq_le hpow_le (by positivity) hm_pos.le
    _ = 384 / (m : ℝ) ^ 2 := by field_simp [ne_of_gt hm_pos]
    _ ≤ 1 / 1600 := by
          rw [div_le_div_iff₀ (pow_pos hm_pos 2) (by norm_num)]
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
          have h1 : (10 : ℝ) ^ 94 ≤ (m : ℝ) ^ 2 := by
            calc (10 : ℝ) ^ 94 ≤ (m : ℝ) := hm_r
              _ = (m : ℝ) * 1 := (mul_one _).symm
              _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge1 hm_pos.le
              _ = (m : ℝ) ^ 2 := (sq _).symm
          linarith

/-- Helper: if `k` is within `C_off` of a reference `k₀ ∈ [K_all, K_trunc]`, then `s = n / k`
shifts from `s₀ = n / k₀` by at most `1` eventually, preserving all threshold asymptotics! -/
theorem offset_k_asymptotics_eventually {c : ℝ} (hc : 0 < c) {C_off : ℕ}
    {k : ℕ → ℕ} (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n ∧ k₀ ≤ k n + C_off ∧ k n ≤ k₀ + C_off) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let q := -Real.log (1 - p)
      let s := (n : ℝ) / (k n : ℝ)
      0 < p ∧ p ≤ 1 / 2 ∧ 0 < q ∧ q ≤ 1 / (18000 : ℝ) ^ 2
      ∧ (10 : ℕ) ^ 94 + 10 ≤ k n ∧ k n ≤ n
      ∧ (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s
      ∧ s ≤ (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
      ∧ |q * s / 2 - (Real.log (n : ℝ) - Real.log s)| ≤ (14 * c + 60) / Real.log (n : ℝ)
      ∧ (2 / q) * (1 - (18 * c + 70) / Real.log (n : ℝ)) ≤ (alphaPlus c n : ℝ) - s
      ∧ (alphaPlus c n : ℝ) - s ≤ (2 / q) * (1 + (18 * c + 70) / Real.log (n : ℝ))
      ∧ Real.sqrt (k n : ℝ) * (1 / Real.sqrt q) * (3 / 4 : ℝ) ^ (k n) ≤ 1 / 1600
      ∧ Real.sqrt ((k n - 1 : ℕ) : ℝ) * (1 / Real.sqrt q) * (3 / 4 : ℝ) ^ (k n - 1) ≤ 1 / 1600 := by
  have hK := K_thresholds_asymptotics_eventually hc
  have hlog_top := tendsto_log_nat_atTop
  have hlog_pow4 := tendsto_log_pow_div_rpow_zero 4 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [Filter.eventually_ge_atTop (max 1000 (C_off + 10)),
    hlog_top.eventually (Filter.eventually_ge_atTop (1000 * c + 1000)),
    hlog_pow4.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c ^ 2 / ((C_off : ℝ) + 1) / 1000)),
    hK, hk_near]
    with n hn_big hlog_ge_c hpow4 hKn hnear
  rcases hnear with ⟨k₀, hk₀_lo, hk₀_hi, hk₀_le, hk_le⟩
  rcases hKn with ⟨hp_pos, hp_half, hq_pos, hq_small, hk₁_big, hk₁_le_k₂, hk₂_le_n, hbal_fn, hdiff_fn⟩
  set p := c / Real.log (n : ℝ)
  set q := -Real.log (1 - p)
  set a := alphaPlus c n
  set s₀ := (n : ℝ) / (k₀ : ℝ)
  set s := (n : ℝ) / (k n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hq_le_2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
  have hbal₀ := hbal_fn k₀ hk₀_lo hk₀_hi
  have hdiff₀ := hdiff_fn k₀ hk₀_lo hk₀_hi
  have hs₀_lo : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s₀ := hdiff₀.1
  have hs₀_hi : s₀ ≤ (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := hdiff₀.2.1
  have hk₀_big : (10 : ℕ) ^ 96 ≤ k₀ := le_trans hk₁_big hk₀_lo
  -- Also ensure `C_off + 10 ≤ k₀`? Wait: `C_off` is fixed while `k₀ → ∞`!
  -- Actually `k₀ ≥ n / s₀ ≥ (c / 2.2) * n / (log n)^2`: let's prove `2 * C_off + 100 ≤ k₀` from `hpow4`!
  have hk₀_ge_n : (n : ℝ) / ((2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2) ≤ (k₀ : ℝ) := by
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) = s₀ * (k₀ : ℝ) := (div_mul_cancel₀ (n : ℝ) hk₀_pos.ne').symm
    have h2 := mul_le_mul_of_nonneg_right hs₀_hi hk₀_pos.le
    linarith
  have hlog4_lt : (Real.log (n : ℝ)) ^ 4 / Real.sqrt (n : ℝ) < c ^ 2 / ((C_off : ℝ) + 1) / 1000 := by
    have hn_half : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hpow4
    rwa [hn_half] at hpow4
  have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt zero_le_one hn_pos.le]; exact_mod_cast (by omega : 1 ≤ n)
    have hms := Real.mul_self_sqrt hn_pos.le
    nlinarith only [h1, hms]
  have hs₀_sq_le : ((C_off : ℝ) + 1) * s₀ ^ 2 ≤ (n : ℝ) / 100 := by
    have hs₀_sq : s₀ ^ 2 ≤ (2.2 / c) ^ 2 * (Real.log (n : ℝ)) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hs₀_hi 2
      simpa [mul_pow, ← pow_mul] using this
    have h4_n : (Real.log (n : ℝ)) ^ 4 / (n : ℝ) < c ^ 2 / ((C_off : ℝ) + 1) / 1000 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn_pos) hsq_le_n) hlog4_lt
    have h4_mul : (Real.log (n : ℝ)) ^ 4 ≤ (c ^ 2 / ((C_off : ℝ) + 1) / 1000) * (n : ℝ) :=
      (div_le_iff₀ hn_pos).mp h4_n.le
    have h1 := mul_le_mul_of_nonneg_left hs₀_sq (by positivity : (0 : ℝ) ≤ (C_off : ℝ) + 1)
    have h2 := mul_le_mul_of_nonneg_left h4_mul (by positivity : (0 : ℝ) ≤ ((C_off : ℝ) + 1) * (2.2 / c) ^ 2)
    have hcan : ((C_off : ℝ) + 1) * (2.2 / c) ^ 2 * (c ^ 2 / ((C_off : ℝ) + 1) / 1000 * (n : ℝ))
        = (2.2 ^ 2 / 1000) * (n : ℝ) := by
      have hC_pos : (0 : ℝ) < (C_off : ℝ) + 1 := by positivity
      field_simp [ne_of_gt hc, ne_of_gt hC_pos]
    have hcoef : (2.2 : ℝ) ^ 2 / 1000 ≤ 1 / 100 := by norm_num
    have h3 : (2.2 ^ 2 / 1000) * (n : ℝ) ≤ (n : ℝ) / 100 := by nlinarith only [hcoef, hn_pos]
    have hassoc : ((C_off : ℝ) + 1) * ((2.2 / c) ^ 2 * (Real.log (n : ℝ)) ^ 4)
        = ((C_off : ℝ) + 1) * (2.2 / c) ^ 2 * (Real.log (n : ℝ)) ^ 4 := by ring
    linarith
  -- Deduce `2 * C_off + 100 ≤ k₀` (so `k n ≥ k₀ / 2 ≥ 10^94 + 10` and `k n ≤ n`!)
  have h2C_le_k₀ : 2 * C_off + 200 ≤ k₀ := by
    have hk₀_ge : 100 * ((C_off : ℝ) + 1) * s₀ ≤ (k₀ : ℝ) := by
      have hs₀_pos : 0 < s₀ := by positivity
      have h1 : (n : ℝ) / s₀ = (k₀ : ℝ) := by dsimp only [s₀]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < (k₀ : ℝ))]
      rw [← h1, le_div_iff₀ hs₀_pos]; linarith
    have hs₀_ge10 : 10 ≤ s₀ := by
      have h1000 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
      have hrew : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.4 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
      rw [hrew] at hs₀_lo; nlinarith only [hs₀_lo, h1000, hlog_ge_c, hc]
    have hreal : ((2 * C_off + 200 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by
      have hC_nn : (0 : ℝ) ≤ (C_off : ℝ) := Nat.cast_nonneg C_off
      push_cast; nlinarith only [hk₀_ge, hs₀_ge10, hC_nn]
    exact_mod_cast hreal
  have hk_ge_half : (k₀ : ℝ) / 2 ≤ (k n : ℝ) := by
    have : k₀ ≤ 2 * k n := by omega
    have hreal : (k₀ : ℝ) ≤ 2 * (k n : ℝ) := by exact_mod_cast this
    linarith
  have hk_big : (10 : ℕ) ^ 94 + 10 ≤ k n := by
    have h2 : 2 * ((10 : ℕ) ^ 94 + 10) ≤ k₀ := le_trans (by norm_num) hk₀_big
    have hle : k₀ ≤ 2 * k n := by omega
    omega
  have hs_diff : |s - s₀| ≤ 1 := by
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k n : ℝ) := lt_of_lt_of_le (by positivity) hk_ge_half
    have hrew : s - s₀ = (n : ℝ) * ((k₀ : ℝ) - (k n : ℝ)) / ((k n : ℝ) * (k₀ : ℝ)) := by
      dsimp only [s, s₀]; field_simp [ne_of_gt hk_pos, ne_of_gt hk₀_pos]
    rw [hrew, abs_div, abs_mul, abs_of_pos hn_pos, abs_of_pos (mul_pos hk_pos hk₀_pos)]
    have hkd : |(k₀ : ℝ) - (k n : ℝ)| ≤ (C_off : ℝ) := by
      rw [abs_le]
      have h1 : (k₀ : ℝ) ≤ (k n : ℝ) + (C_off : ℝ) := by exact_mod_cast hk₀_le
      have h2 : (k n : ℝ) ≤ (k₀ : ℝ) + (C_off : ℝ) := by exact_mod_cast hk_le
      constructor <;> linarith
    have hnum : (n : ℝ) * |(k₀ : ℝ) - (k n : ℝ)| ≤ (n : ℝ) * ((C_off : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
    have hden : (k₀ : ℝ) ^ 2 / 2 ≤ (k n : ℝ) * (k₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hk_ge_half hk₀_pos.le; linarith
    have hn_eq : (n : ℝ) = s₀ * (k₀ : ℝ) := (div_mul_cancel₀ (n : ℝ) hk₀_pos.ne').symm
    have hden_ge : (n : ℝ) * ((C_off : ℝ) + 1) ≤ (k n : ℝ) * (k₀ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hs₀_sq_le (pow_nonneg hk₀_pos.le 2)
      have h2 : ((C_off : ℝ) + 1) * s₀ ^ 2 * (k₀ : ℝ) ^ 2 = (n : ℝ) ^ 2 * ((C_off : ℝ) + 1) := by
        rw [hn_eq]; ring
      have h3 : (n : ℝ) ^ 2 * ((C_off : ℝ) + 1) ≤ (n : ℝ) * ((k₀ : ℝ) ^ 2 / 100) := by linarith
      have h4 : (n : ℝ) * ((C_off : ℝ) + 1) ≤ (k₀ : ℝ) ^ 2 / 100 := by
        have h3' : (n : ℝ) * ((n : ℝ) * ((C_off : ℝ) + 1)) ≤ (n : ℝ) * ((k₀ : ℝ) ^ 2 / 100) := by linarith
        exact (mul_le_mul_iff_right₀ hn_pos).mp h3'
      linarith [pow_nonneg hk₀_pos.le 2]
    rw [div_le_one (mul_pos hk_pos hk₀_pos)]
    linarith
  have hk_le_n : k n ≤ n := by
    have hs₀_ge10 : 10 ≤ s₀ := by
      have h1000 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
      have hrew : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.4 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
      rw [hrew] at hs₀_lo; nlinarith only [hs₀_lo, h1000, hlog_ge_c, hc]
    have hk₀_le_half : (k₀ : ℝ) ≤ (n : ℝ) / 2 := by
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
      have hn_eq : (n : ℝ) = s₀ * (k₀ : ℝ) := (div_mul_cancel₀ (n : ℝ) hk₀_pos.ne').symm
      nlinarith only [hn_eq, hs₀_ge10, hk₀_pos]
    have hk₀_nat : 2 * k₀ ≤ n := by exact_mod_cast (show (2 : ℝ) * (k₀ : ℝ) ≤ (n : ℝ) by linarith)
    omega
  have h1_le_01 : (1 : ℝ) ≤ (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
    have h1000 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
    have hrew : (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 0.1 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
    rw [hrew]; nlinarith only [h1000, hlog_ge_c, hc]
  have hs_lo13 : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ s := by
    have h13 : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
        = (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by ring
    linarith [(abs_le.mp hs_diff).1]
  have hs_hi23 : s ≤ (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
    have h23 : (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
        = (2.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (0.1 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by ring
    linarith [(abs_le.mp hs_diff).2]
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo13
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by positivity) hs₀_lo
  have hlog_s_diff : |Real.log s - Real.log s₀| ≤ 1 / Real.log (n : ℝ) := by
    have hmin_ge : Real.log (n : ℝ) ≤ min s s₀ := by
      have h1000 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
      have h1 : Real.log (n : ℝ) ≤ (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
        have hrew : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.3 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
        rw [hrew]; nlinarith only [h1000, hlog_pos]
      exact le_min (le_trans h1 hs_lo13) (le_trans h1 (by
        have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
        have : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
            = 0.1 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
        linarith))
    rw [abs_le]
    constructor
    · have h1 : Real.log s₀ - Real.log s ≤ (s₀ - s) / s := by
        rw [← Real.log_div (ne_of_gt hs₀_pos) (ne_of_gt hs_pos)]
        have := Real.log_le_sub_one_of_pos (div_pos hs₀_pos hs_pos)
        have hrew : s₀ / s - 1 = (s₀ - s) / s := by field_simp [ne_of_gt hs_pos]
        linarith
      have h2 : (s₀ - s) / s ≤ 1 / Real.log (n : ℝ) := by
        calc (s₀ - s) / s ≤ 1 / s := div_le_div_of_nonneg_right (by linarith [(abs_le.mp hs_diff).1]) hs_pos.le
          _ ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlog_pos (le_trans hmin_ge (min_le_left _ _))
      linarith
    · have h1 : Real.log s - Real.log s₀ ≤ (s - s₀) / s₀ := by
        rw [← Real.log_div (ne_of_gt hs_pos) (ne_of_gt hs₀_pos)]
        have := Real.log_le_sub_one_of_pos (div_pos hs_pos hs₀_pos)
        have hrew : s / s₀ - 1 = (s - s₀) / s₀ := by field_simp [ne_of_gt hs₀_pos]
        linarith
      have h2 : (s - s₀) / s₀ ≤ 1 / Real.log (n : ℝ) := by
        calc (s - s₀) / s₀ ≤ 1 / s₀ := div_le_div_of_nonneg_right (abs_le.mp hs_diff).2 hs₀_pos.le
          _ ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlog_pos (le_trans hmin_ge (min_le_right _ _))
      linarith
  have hq_half_le : q / 2 ≤ c / Real.log (n : ℝ) := by dsimp only [p] at hq_le_2p; linarith
  have hbal_s : |q * s / 2 - (Real.log (n : ℝ) - Real.log s)| ≤ (14 * c + 60) / Real.log (n : ℝ) := by
    have hq_diff : |q * s / 2 - q * s₀ / 2| ≤ c / Real.log (n : ℝ) := by
      have hrew : q * s / 2 - q * s₀ / 2 = (q / 2) * (s - s₀) := by ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < q / 2)]
      calc q / 2 * |s - s₀| ≤ q / 2 * 1 := mul_le_mul_of_nonneg_left hs_diff (by positivity)
        _ ≤ c / Real.log (n : ℝ) := by linarith
    have hsum : (12 * c + 50) / Real.log (n : ℝ) + c / Real.log (n : ℝ) + 1 / Real.log (n : ℝ)
        ≤ (14 * c + 60) / Real.log (n : ℝ) := by
      have h1 : (12 * c + 50) / Real.log (n : ℝ) + c / Real.log (n : ℝ) + 1 / Real.log (n : ℝ)
          = (13 * c + 51) / Real.log (n : ℝ) := by ring
      rw [h1]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    rw [abs_le] at hbal₀ hlog_s_diff hq_diff ⊢
    constructor <;> linarith
  have hdiff_s_lo : (2 / q) * (1 - (18 * c + 70) / Real.log (n : ℝ)) ≤ (a : ℝ) - s := by
    have h1 : 1 ≤ (2 / q) * (c / Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hq_half_le (by positivity : (0 : ℝ) ≤ 2 / q)
      have hcan : (2 / q) * (q / 2) = 1 := by field_simp [ne_of_gt hq_pos]
      linarith
    have h2 : (15 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ) ≤ (18 * c + 70) / Real.log (n : ℝ) := by
      have : (15 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ) = (16 * c + 60) / Real.log (n : ℝ) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    have h3 := mul_le_mul_of_nonneg_left (show 1 - (18 * c + 70) / Real.log (n : ℝ)
        ≤ 1 - (15 * c + 60) / Real.log (n : ℝ) - c / Real.log (n : ℝ) by linarith) (by positivity : (0 : ℝ) ≤ 2 / q)
    linarith [hdiff₀.2.2.1, (abs_le.mp hs_diff).2]
  have hdiff_s_hi : (a : ℝ) - s ≤ (2 / q) * (1 + (18 * c + 70) / Real.log (n : ℝ)) := by
    have h1 : 1 ≤ (2 / q) * (c / Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hq_half_le (by positivity : (0 : ℝ) ≤ 2 / q)
      have hcan : (2 / q) * (q / 2) = 1 := by field_simp [ne_of_gt hq_pos]
      linarith
    have h2 : (15 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ) ≤ (18 * c + 70) / Real.log (n : ℝ) := by
      have : (15 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ) = (16 * c + 60) / Real.log (n : ℝ) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    have h3 := mul_le_mul_of_nonneg_left (show 1 + (15 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ)
        ≤ 1 + (18 * c + 70) / Real.log (n : ℝ) by linarith) (by positivity : (0 : ℝ) ≤ 2 / q)
    linarith [hdiff₀.2.2.2, (abs_le.mp hs_diff).1]
  have h1q_le_km : ∀ m : ℕ, k n - 1 ≤ m → 1 / q ≤ (m : ℝ) := by
    intro m hm_ge
    have h1 : 1 / q ≤ Real.log (n : ℝ) / c := by
      calc 1 / q ≤ 1 / (c / Real.log (n : ℝ)) := one_div_le_one_div_of_le hp_pos hq_lo
        _ = Real.log (n : ℝ) / c := by field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
    have h2 : Real.log (n : ℝ) / c ≤ s₀ := by
      have hrew : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.4 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
      rw [hrew] at hs₀_lo
      have hlog1 : 1 ≤ Real.log (n : ℝ) := by linarith
      have hlc_nn : 0 ≤ Real.log (n : ℝ) / c := by positivity
      nlinarith only [hs₀_lo, hlog1, hlc_nn]
    have h3 : s₀ ≤ (k₀ : ℝ) / 100 := by
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
      have hn_eq : (n : ℝ) = s₀ * (k₀ : ℝ) := (div_mul_cancel₀ (n : ℝ) hk₀_pos.ne').symm
      have h1' : s₀ ^ 2 ≤ s₀ * (k₀ : ℝ) / 100 := by
        have hC_nn : (0 : ℝ) ≤ (C_off : ℝ) := Nat.cast_nonneg C_off
        have : (1 : ℝ) ≤ (C_off : ℝ) + 1 := by linarith
        have := mul_le_mul_of_nonneg_right this (sq_nonneg s₀)
        linarith
      have h2' : s₀ * s₀ ≤ s₀ * ((k₀ : ℝ) / 100) := by linarith
      exact (mul_le_mul_iff_right₀ hs₀_pos).mp h2'
    have h4 : (k₀ : ℝ) / 100 ≤ (m : ℝ) := by
      have hkm : k₀ ≤ 4 * m := by omega
      have hkm_r : (k₀ : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hkm
      linarith
    linarith
  exact ⟨hp_pos, hp_half, hq_pos, hq_small, hk_big, hk_le_n, hs_lo13, hs_hi23,
    hbal_s, hdiff_s_lo, hdiff_s_hi,
    sqrt_mul_inv_sqrt_mul_three_fourths_pow_le hq_pos (by omega) (h1q_le_km (k n) (by omega)),
    sqrt_mul_inv_sqrt_mul_three_fourths_pow_le hq_pos (by omega) (h1q_le_km (k n - 1) le_rfl)⟩

/-- **Shared Saddle-Point & Interior-Mode Package:**
Given the pointwise asymptotics from `offset_k_asymptotics_eventually` and any cutoff
`M` with `alphaPlus c n ≤ M`, constructs the exact mean-matched tilt `ν > 0` and interior
unimodal mode `a₀ ≤ M` satisfying all hypotheses of `tiltedPMF_master_lclt_hypotheses`
and `tiltedPMF_lclt_upper` / `tiltedPMF_lclt_lower`! -/
theorem tilted_saddle_package {c : ℝ} {n k M : ℕ}
    (hc : 0 < c) (hlog_ge : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hp_pos : 0 < c / Real.log (n : ℝ))
    (hq_pos : 0 < -Real.log (1 - c / Real.log (n : ℝ)))
    (hq_small : -Real.log (1 - c / Real.log (n : ℝ)) ≤ 1 / (18000 : ℝ) ^ 2)
    (haM : alphaPlus c n ≤ M)
    (hs_lo : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hdiff_lo : (2 / (-Real.log (1 - c / Real.log (n : ℝ))))
        * (1 - (18 * c + 70) / Real.log (n : ℝ)) ≤ (alphaPlus c n : ℝ) - (n : ℝ) / (k : ℝ)) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    let σ₀ := 1 / Real.sqrt q
    let s := (n : ℝ) / (k : ℝ)
    ∃ ν : ℝ, 0 < ν ∧ finMean M (tiltedPMF M ν q) = s ∧
      ∃ a₀ : ℕ, a₀ ≤ M
        ∧ (∀ a < a₀, tiltedWeight ν q a ≤ tiltedWeight ν q (a + 1))
        ∧ (∀ a, a₀ ≤ a → a < M → tiltedWeight ν q (a + 1) ≤ tiltedWeight ν q a)
        ∧ 100 * σ₀ ^ 2 ≤ (a₀ : ℝ)
        ∧ a₀ + ⌊σ₀⌋₊ + 1 ≤ M
        ∧ (1 / 6) * σ₀ * tiltedWeight ν q a₀ ≤ tiltedZ M ν q
        ∧ tiltedZ M ν q ≤ 12 * σ₀ * tiltedWeight ν q a₀
        ∧ 1 / (12 * σ₀) ≤ tiltedPMF M ν q a₀
        ∧ tiltedPMF M ν q a₀ ≤ 6 / σ₀
        ∧ |s - (a₀ : ℝ)| ≤ 240 * σ₀ := by
  intro q σ₀ s
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : c / Real.log (n : ℝ) ≤ q := by
    dsimp only [q]
    have hlt : c / Real.log (n : ℝ) < 1 := by
      rw [div_lt_one hlog_pos]; linarith
    linarith [log_one_sub_le hlt]
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by
    dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  have h1q_le : 1 / q ≤ Real.log (n : ℝ) / c := by
    calc 1 / q ≤ 1 / (c / Real.log (n : ℝ)) := one_div_le_one_div_of_le hp_pos hq_lo
      _ = Real.log (n : ℝ) / c := by field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
  have hs_ge200 : 200 * σ₀ ^ 2 ≤ s := by
    rw [hσ₀_sq]
    have h1 : 200 * (Real.log (n : ℝ) / c) ≤ (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
      have hrew : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
          = 1.3 * Real.log (n : ℝ) * (Real.log (n : ℝ) / c) := by ring
      rw [hrew]
      have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
      nlinarith only [hlog_ge, hc, hnn]
    linarith
  have hgap_ge : (1 / 2) * σ₀ ^ 2 ≤ (alphaPlus c n : ℝ) - s := by
    rw [hσ₀_sq]
    have hfrac : (18 * c + 70) / Real.log (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hlog_pos]; linarith
    have h1 : (2 / q) * (3 / 4 : ℝ) ≤ (2 / q) * (1 - (18 * c + 70) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 / 2) * (1 / q) ≤ (2 / q) * (3 / 4 : ℝ) := by
      have h2q : 2 / q = 2 * (1 / q) := by ring
      have : (0 : ℝ) < 1 / q := by positivity
      linarith
    have hdiff_lo' : (2 / q) * (1 - (18 * c + 70) / Real.log (n : ℝ)) ≤ (alphaPlus c n : ℝ) - s := hdiff_lo
    linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (by rw [hσ₀_sq]; positivity) hs_ge200
  have haM_r : (alphaPlus c n : ℝ) ≤ (M : ℝ) := by exact_mod_cast haM
  have hs_hi : s + (1 / 2) * σ₀ ^ 2 ≤ (M : ℝ) := by linarith
  have hs_ltM : s < (M : ℝ) := by
    have : 0 < (1 / 2) * σ₀ ^ 2 := by rw [hσ₀_sq]; positivity
    linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by
      have h1 : (1 : ℝ) ≤ 200 * σ₀ ^ 2 := by
        rw [hσ₀_sq]
        have : 1 ≤ 1 / q := by rw [le_div_iff₀ hq_pos]; linarith
        linarith
      linarith
    exact_mod_cast this
  obtain ⟨ν, hν_pos, hν_mean⟩ := exists_tiltedMean_eq hM1 q hs_pos hs_ltM
  obtain ⟨a₀, ha₀_le, hinc, hdec⟩ := exists_tiltedMode M hν_pos hq_pos.le
  have hint := tilted_mode_interior_of_mean hν_pos hq_pos hq_small ha₀_le hinc hdec
    (by rw [hν_mean]; exact hs_ge200) (by rw [hν_mean]; exact hs_hi)
  have hq1 : q ≤ 1 / 10000 := le_trans hq_small (by norm_num)
  have hm := tiltedPMF_master_lclt_hypotheses hν_pos hq_pos hq1 ha₀_le hinc hdec hint.1 hint.2
  refine ⟨ν, hν_pos, hν_mean, a₀, ha₀_le, hinc, hdec, hint.1, hint.2, hm.1, hm.2.1, hm.2.2.1,
    hm.2.2.2.1, ?_⟩
  exact hν_mean ▸ hm.2.2.2.2.1

/-- **Pointwise Tail Evaluation of `tiltedPMF M ν q` at `a` Near `s + 2 / q`:**
For any `0 < η ≤ 1 / 8`, whenever `a` satisfies `(2 / q) * (1 - η) ≤ a - a₀ ≤ (2 / q) * (1 + η)`,
`a ≤ M`, `1 / a₀ ≤ q / log n`, and `log n ≥ max 100 (100 * c)`, we obtain the clean two-sided
power-law sandwich `1 / (12 * σ₀) * exp (-(2 / c) * (1 + 5 * η) * log n) ≤ w a ≤ exp (-(2 / c) * (1 - 3 * η) * log n)`. -/
theorem tiltedPMF_tail_sandwich {c η : ℝ} {n M a₀ a : ℕ} {ν : ℝ}
    (hc : 0 < c) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8)
    (hlog_ge : max (100 * c) 100 ≤ Real.log (n : ℝ))
    (hlog_η : (10 * c + 20) / Real.log (n : ℝ) ≤ η)
    (hν : 0 < ν) (ha₀_le : a₀ ≤ M) (ha_leM : a ≤ M) (ha₀_le_a : a₀ ≤ a)
    (hinc : ∀ j < a₀, tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) j
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1))
    (hdec : ∀ j, a₀ ≤ j → j < M → tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1)
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) j)
    (ha₀_lo : 100 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))⌋₊ + 1 ≤ M)
    (hinv_a₀ : 1 / (a₀ : ℝ) ≤ (-Real.log (1 - c / Real.log (n : ℝ))) / Real.log (n : ℝ))
    (hu_lo : (2 / (-Real.log (1 - c / Real.log (n : ℝ)))) * (1 - η) ≤ (a : ℝ) - (a₀ : ℝ))
    (hu_hi : (a : ℝ) - (a₀ : ℝ) ≤ (2 / (-Real.log (1 - c / Real.log (n : ℝ)))) * (1 + η))
    (hwa₀_lo : 1 / (12 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
      ≤ tiltedPMF M ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀)
    (hwa₀_hi : tiltedPMF M ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀
      ≤ 6 / (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ))))) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    let σ₀ := 1 / Real.sqrt q
    (1 / (12 * σ₀)) * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ))
        ≤ tiltedPMF M ν q a
      ∧ tiltedPMF M ν q a ≤ Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ)) := by
  intro q σ₀
  set p := c / Real.log (n : ℝ)
  set u := a - a₀
  have hlog_ge100 : 100 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog_ge
  have hlog_ge100c : 100 * c ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_ge
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp_pos : 0 < p := div_pos hc hlog_pos
  have hp_le : p ≤ 1 / 100 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le (by linarith : p ≤ 1 / 2)]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_le]
  have hq_le : q ≤ 1 / 50 := by linarith
  have h2q_hi : 2 / q ≤ (2 / c) * Real.log (n : ℝ) := by
    calc 2 / q ≤ 2 / p := div_le_div_of_nonneg_left (by norm_num) hp_pos hq_lo
      _ = (2 / c) * Real.log (n : ℝ) := by dsimp only [p]; field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
  have h2q_lo : (2 / c) * Real.log (n : ℝ) - 2 ≤ 2 / q := by
    have hq_fac : q ≤ p * (1 + p) := by nlinarith only [hq_hi]
    have h1 : 2 / (p * (1 + p)) ≤ 2 / q :=
      div_le_div_of_nonneg_left (by norm_num) hq_pos hq_fac
    have h2 : 2 / p * (1 - p) ≤ 2 / (p * (1 + p)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hp_pos (by positivity)]
      have hsq : 0 ≤ p ^ 2 := sq_nonneg p
      nlinarith only [hp_pos, hsq]
    have h3 : 2 / p * (1 - p) = (2 / c) * Real.log (n : ℝ) - 2 := by
      dsimp only [p]; field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
    linarith
  have hu_cast : (u : ℝ) = (a : ℝ) - (a₀ : ℝ) := Nat.cast_sub ha₀_le_a
  have ha_eq : a = a₀ + u := (Nat.add_sub_of_le ha₀_le_a).symm
  have hZ_pos : 0 < tiltedZ M ν q := tiltedZ_pos M hν q
  have hw_ratio : tiltedPMF M ν q a = tiltedPMF M ν q a₀ * (tiltedWeight ν q a / tiltedWeight ν q a₀) := by
    simp only [tiltedPMF, ha_leM, ha₀_le, ↓reduceIte]
    field_simp [ne_of_gt hZ_pos, ne_of_gt (tiltedWeight_pos hν q a₀)]
  have hσ₀_ge6 : 6 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_pos)]
    have hsq : Real.sqrt q ≤ 1 / 6 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have ha₀_pos : 1 ≤ a₀ := by
    have hσ2 : (1 : ℝ) ≤ (1 / Real.sqrt q) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le, one_le_div hq_pos]; linarith
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by linarith
    exact_mod_cast this
  have hmode_l : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := by
    have h1 := hinc (a₀ - 1) (by omega)
    rwa [Nat.sub_add_cancel ha₀_pos] at h1
  have hmode_r : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ := by
    have ha₀_ltM : a₀ < M := by omega
    exact hdec a₀ le_rfl ha₀_ltM
  have h2c_log_pos : 0 < (2 / c) * Real.log (n : ℝ) := by positivity
  have hc_div : (2 * c + 10) / Real.log (n : ℝ) ≤ η := by
    have h1 : (2 * c + 10) / Real.log (n : ℝ) ≤ (10 * c + 20) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    linarith
  constructor
  · -- Lower bound via `tiltedWeight_add_ge`
    have hge := tiltedWeight_add_ge hν ha₀_pos hmode_l u
    rw [← ha_eq] at hge
    have hrat_ge : Real.exp (-(q + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2)
        ≤ tiltedWeight ν q a / tiltedWeight ν q a₀ :=
      (le_div_iff₀ (tiltedWeight_pos hν q a₀)).mpr (by linarith)
    have harg_le : (q + 1 / (a₀ : ℝ)) * (u : ℝ) * ((u : ℝ) + 1) / 2
        ≤ (2 / c) * (1 + 5 * η) * Real.log (n : ℝ) := by
      have hinv_a₀' : 1 / (a₀ : ℝ) ≤ q / Real.log (n : ℝ) := hinv_a₀
      have hq_plus : q + 1 / (a₀ : ℝ) ≤ q * (1 + 1 / Real.log (n : ℝ)) := by
        have hrew : q * (1 + 1 / Real.log (n : ℝ)) = q + q / Real.log (n : ℝ) := by ring
        linarith
      have hu_nn : 0 ≤ (u : ℝ) := Nat.cast_nonneg u
      have hu_hi' : (u : ℝ) ≤ (2 / q) * (1 + η) := by rw [hu_cast]; exact hu_hi
      have hu1_hi : (u : ℝ) + 1 ≤ (2 / q) * (1 + η + q / 2) := by
        have hcan : (2 / q) * (q / 2) = 1 := by field_simp [ne_of_gt hq_pos]
        linarith
      have hprod_u : (u : ℝ) * ((u : ℝ) + 1) ≤ (2 / q) ^ 2 * ((1 + η) * (1 + η + q / 2)) := by
        have := mul_le_mul hu_hi' hu1_hi (by positivity) (by positivity)
        linarith
      have hmul1 : (q + 1 / (a₀ : ℝ)) * ((u : ℝ) * ((u : ℝ) + 1))
          ≤ (q * (1 + 1 / Real.log (n : ℝ))) * ((2 / q) ^ 2 * ((1 + η) * (1 + η + q / 2))) :=
        mul_le_mul hq_plus hprod_u (by positivity) (by positivity)
      have hcan : (q * (1 + 1 / Real.log (n : ℝ))) * ((2 / q) ^ 2 * ((1 + η) * (1 + η + q / 2))) / 2
          = (2 / q) * ((1 + 1 / Real.log (n : ℝ)) * (1 + η) * (1 + η + q / 2)) := by
        field_simp [ne_of_gt hq_pos]
      have hinvlog : 1 / Real.log (n : ℝ) ≤ η / 10 := by
        have h1 : 10 / Real.log (n : ℝ) ≤ (10 * c + 20) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hlog_pos.le
        have hrew : 10 / Real.log (n : ℝ) = 10 * (1 / Real.log (n : ℝ)) := by ring
        linarith
      have hq2_le : q / 2 ≤ η / 10 := by
        have h1 : p ≤ η / 10 := by
          have h10 : 10 * c / Real.log (n : ℝ) ≤ (10 * c + 20) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlog_pos.le
          have hrew : 10 * c / Real.log (n : ℝ) = 10 * p := by dsimp only [p]; ring
          linarith
        linarith
      have hfac_le : (1 + 1 / Real.log (n : ℝ)) * (1 + η) * (1 + η + q / 2) ≤ 1 + 5 * η := by
        have h12 : (1 + 1 / Real.log (n : ℝ)) * (1 + η) ≤ 1 + 1.5 * η := by
          nlinarith only [hη0, hη1, hinvlog]
        have h3 : 1 + η + q / 2 ≤ 1 + 1.1 * η := by linarith
        have hmul3 := mul_le_mul h12 h3 (by positivity) (by positivity)
        nlinarith only [hmul3, hη0, hη1]
      have hstep : (2 / q) * ((1 + 1 / Real.log (n : ℝ)) * (1 + η) * (1 + η + q / 2))
          ≤ ((2 / c) * Real.log (n : ℝ)) * (1 + 5 * η) :=
        mul_le_mul h2q_hi hfac_le (by positivity) (by positivity)
      linarith
    have hexp_ge : Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ))
        ≤ tiltedWeight ν q a / tiltedWeight ν q a₀ :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) hrat_ge
    rw [hw_ratio]
    exact mul_le_mul hwa₀_lo hexp_ge (Real.exp_pos _).le (tiltedPMF_nonneg M hν q a₀)
  · -- Upper bound via `tiltedWeight_add_le`
    have hle := tiltedWeight_add_le hν hq_pos.le a₀ hmode_r u
    rw [← ha_eq] at hle
    have hrat_le : tiltedWeight ν q a / tiltedWeight ν q a₀
        ≤ Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) :=
      (div_le_iff₀ (tiltedWeight_pos hν q a₀)).mpr (by linarith)
    have hwa₀_le1 : tiltedPMF M ν q a₀ ≤ 1 := by
      have hwa₀_hi' : tiltedPMF M ν q a₀ ≤ 6 / σ₀ := hwa₀_hi
      have h1 : 6 / σ₀ ≤ 1 := (div_le_one (by linarith)).mpr hσ₀_ge6
      linarith
    have harg_ge : (2 / c) * (1 - 3 * η) * Real.log (n : ℝ)
        ≤ q / 2 * (u : ℝ) * ((u : ℝ) - 1) := by
      have hu_lo' : (2 / q) * (1 - η) ≤ (u : ℝ) := by rw [hu_cast]; exact hu_lo
      have hu1_lo : (2 / q) * (1 - η - q / 2) ≤ (u : ℝ) - 1 := by
        have hcan : (2 / q) * (q / 2) = 1 := by field_simp [ne_of_gt hq_pos]
        linarith
      have h1m_nn : 0 ≤ 1 - η - q / 2 := by linarith
      have hprod_u : (2 / q) ^ 2 * ((1 - η) * (1 - η - q / 2)) ≤ (u : ℝ) * ((u : ℝ) - 1) := by
        have := mul_le_mul hu_lo' hu1_lo (by positivity) (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hprod_u (by positivity : (0 : ℝ) ≤ q / 2)
      have hcan : q / 2 * ((2 / q) ^ 2 * ((1 - η) * (1 - η - q / 2)))
          = (2 / q) * ((1 - η) * (1 - η - q / 2)) := by field_simp [ne_of_gt hq_pos]
      have hq2_le : q / 2 ≤ η / 10 := by
        have h1 : p ≤ η / 10 := by
          have h10 : 10 * c / Real.log (n : ℝ) ≤ (10 * c + 20) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlog_pos.le
          have hrew : 10 * c / Real.log (n : ℝ) = 10 * p := by dsimp only [p]; ring
          linarith
        linarith
      have hfac_ge : 1 - 2.2 * η ≤ (1 - η) * (1 - η - q / 2) := by
        nlinarith only [hη0, hη1, hq2_le, hq_pos]
      have h2_le : 2 ≤ 0.8 * η * ((2 / c) * Real.log (n : ℝ)) := by
        have h1 : 2 * c / Real.log (n : ℝ) ≤ η / 5 := by
          have h10 : 10 * c / Real.log (n : ℝ) ≤ (10 * c + 20) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlog_pos.le
          have hrew : 10 * c / Real.log (n : ℝ) = 5 * (2 * c / Real.log (n : ℝ)) := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 / c) * Real.log (n : ℝ))
        have hcan2 : 2 * c / Real.log (n : ℝ) * ((2 / c) * Real.log (n : ℝ)) = 4 := by
          field_simp [ne_of_gt hc, ne_of_gt hlog_pos]; ring
        linarith
      have hstep1 : ((2 / c) * Real.log (n : ℝ) - 2) * (1 - 2.2 * η)
          ≤ (2 / q) * ((1 - η) * (1 - η - q / 2)) :=
        mul_le_mul h2q_lo hfac_ge (by linarith) (by positivity)
      have hstep2 : (2 / c) * (1 - 3 * η) * Real.log (n : ℝ)
          ≤ ((2 / c) * Real.log (n : ℝ) - 2) * (1 - 2.2 * η) := by
        nlinarith only [h2_le, hη0, hη1]
      linarith
    rw [hw_ratio]
    calc
      tiltedPMF M ν q a₀ * (tiltedWeight ν q a / tiltedWeight ν q a₀)
          ≤ 1 * Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) :=
            mul_le_mul hwa₀_le1 hrat_le
              (div_nonneg (tiltedWeight_pos hν q a).le (tiltedWeight_pos hν q a₀).le) zero_le_one
      _ = Real.exp (-q / 2 * (u : ℝ) * ((u : ℝ) - 1)) := one_mul _
      _ ≤ Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)

/-- Modular helper: bridges `tilted_saddle_package` + `offset_k_asymptotics_eventually` directly
to `tiltedPMF_tail_sandwich` for both `a_t = alphaPlus c n` (`add1 = 0`) and `alphaPlus c n + 1` (`add1 = 1`). -/
private lemma tiltedPMF_alphaPlus_offset_sandwich {c η : ℝ} {n k M a₀ : ℕ} {ν : ℝ} {add1 : ℕ}
    (hc : 0 < c) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) (hadd1 : add1 ≤ 1)
    (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hlog_ge2 : (40 * c + 200) / η ≤ Real.log (n : ℝ))
    (hlog_ge3 : (120000 : ℝ) * c / η ^ 2 ≤ Real.log (n : ℝ))
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hq_pos : 0 < -Real.log (1 - c / Real.log (n : ℝ)))
    (hν : 0 < ν) (ha₀_le : a₀ ≤ M) (hat_leM : alphaPlus c n + add1 ≤ M)
    (hinc : ∀ j < a₀, tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) j
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1))
    (hdec : ∀ j, a₀ ≤ j → j < M → tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1)
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) j)
    (ha₀_lo : 100 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))⌋₊ + 1 ≤ M)
    (hs_lo : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hdiff_lo : (2 / (-Real.log (1 - c / Real.log (n : ℝ))))
        * (1 - (18 * c + 70) / Real.log (n : ℝ)) ≤ (alphaPlus c n : ℝ) - (n : ℝ) / (k : ℝ))
    (hdiff_hi : (alphaPlus c n : ℝ) - (n : ℝ) / (k : ℝ)
        ≤ (2 / (-Real.log (1 - c / Real.log (n : ℝ)))) * (1 + (18 * c + 70) / Real.log (n : ℝ)))
    (hwa₀_lo : 1 / (12 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
      ≤ tiltedPMF M ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀)
    (hwa₀_hi : tiltedPMF M ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀
      ≤ 6 / (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
    (hgap : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)|
      ≤ 240 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ))))) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    let σ₀ := 1 / Real.sqrt q
    (1 / (12 * σ₀)) * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ))
        ≤ tiltedPMF M ν q (alphaPlus c n + add1)
      ∧ tiltedPMF M ν q (alphaPlus c n + add1)
        ≤ Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ)) := by
  intro q σ₀
  set p := c / Real.log (n : ℝ)
  set s := (n : ℝ) / (k : ℝ)
  set a := alphaPlus c n
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  have h240_le : 240 * σ₀ + 1 ≤ (2 / q) * (η / 2) := by
    have h1 : 241 / η ≤ σ₀ := by
      dsimp only [σ₀]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_pos)]
      have hsq : Real.sqrt q ≤ η / 241 := by
        rw [Real.sqrt_le_iff]; constructor; positivity
        have h2c : 2 * c / Real.log (n : ℝ) ≤ (η / 241) ^ 2 := by
          rw [div_le_iff₀ hlog_pos]
          have h3 := (div_le_iff₀ (pow_pos hη0 2)).mp hlog_ge3
          have h58081 : (241 : ℝ) ^ 2 = 58081 := by norm_num
          rw [div_pow, h58081]
          have h4 : 2 * c * 58081 ≤ (120000 : ℝ) * c := by linarith
          nlinarith only [h3, h4, hη0, hc]
        have hq_2c : q ≤ 2 * c / Real.log (n : ℝ) := by
          dsimp only [p] at hq_le2p; rwa [mul_div_assoc'] at hq_le2p
        linarith
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 241 / η)
      have hcan : 241 / η * (η / 241) = 1 := by field_simp [ne_of_gt hη0]
      linarith
    have hσ_ge1 : (1 : ℝ) ≤ σ₀ := by
      have : 1 ≤ 241 / η := by rw [le_div_iff₀ hη0]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hσ₀_pos.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul hη0.le
    have hcan2 : 241 / η * σ₀ * η = 241 * σ₀ := by field_simp [ne_of_gt hη0]
    rw [hcan2, ← sq, hσ₀_sq] at hmul2
    have hrew : (2 / q) * (η / 2) = 1 / q * η := by ring
    linarith
  have h18_le : (18 * c + 70) / Real.log (n : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ hlog_pos]; have h := (div_le_iff₀ hη0).mp hlog_ge2; linarith
  have hadd_nn : (0 : ℝ) ≤ (add1 : ℝ) := Nat.cast_nonneg add1
  have hadd_le1 : (add1 : ℝ) ≤ 1 := by exact_mod_cast hadd1
  have hgap' : |s - (a₀ : ℝ)| ≤ 240 * σ₀ := hgap
  have hdiff_lo' : (2 / q) * (1 - (18 * c + 70) / Real.log (n : ℝ)) ≤ (a : ℝ) - s := hdiff_lo
  have hdiff_hi' : (a : ℝ) - s ≤ (2 / q) * (1 + (18 * c + 70) / Real.log (n : ℝ)) := hdiff_hi
  have hu_lo : (2 / q) * (1 - η) ≤ ((a + add1 : ℕ) : ℝ) - (a₀ : ℝ) := by
    push_cast
    have h1 := (abs_le.mp hgap').1
    have h2 : (2 / q) * (1 - η / 2) ≤ (2 / q) * (1 - (18 * c + 70) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hu_hi : ((a + add1 : ℕ) : ℝ) - (a₀ : ℝ) ≤ (2 / q) * (1 + η) := by
    push_cast
    have h1 := (abs_le.mp hgap').2
    have h2 : (2 / q) * (1 + (18 * c + 70) / Real.log (n : ℝ)) ≤ (2 / q) * (1 + η / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have ha₀_le_at : a₀ ≤ a + add1 := by
    have h1m : 0 < 1 - η := by linarith
    have hpos : (0 : ℝ) < (2 / q) * (1 - η) := by positivity
    have : (a₀ : ℝ) ≤ ((a + add1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hinv_a₀ : 1 / (a₀ : ℝ) ≤ q / Real.log (n : ℝ) := by
    have ha₀_ge : Real.log (n : ℝ) / q ≤ (a₀ : ℝ) := by
      have h1 : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (2 / q) * (η / 2) ≤ (a₀ : ℝ) := by
        linarith [(abs_le.mp hgap').2]
      have h2q : 2 / q ≤ (2 / c) * Real.log (n : ℝ) := by
        calc 2 / q ≤ 2 / p := div_le_div_of_nonneg_left (by norm_num) hp_pos hq_lo
          _ = (2 / c) * Real.log (n : ℝ) := by dsimp only [p]; field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
      have h2 : (2 / q) * (η / 2) ≤ (0.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
        have hη_le : η / 2 ≤ 0.1 * Real.log (n : ℝ) := by linarith
        have := mul_le_mul h2q hη_le (by positivity) (by positivity)
        have hrew : 2 / c * Real.log (n : ℝ) * (0.1 * Real.log (n : ℝ)) = 0.2 / c * (Real.log (n : ℝ)) ^ 2 := by ring
        linarith
      have h3 : Real.log (n : ℝ) / q ≤ (1 / c) * (Real.log (n : ℝ)) ^ 2 := by
        calc Real.log (n : ℝ) / q ≤ Real.log (n : ℝ) / p :=
              div_le_div_of_nonneg_left hlog_pos.le hp_pos hq_lo
          _ = (1 / c) * (Real.log (n : ℝ)) ^ 2 := by dsimp only [p]; field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
      have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
      have hrew1 : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (0.2 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
          = 1.1 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
      have hrew2 : (1 / c) * (Real.log (n : ℝ)) ^ 2 = 1 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
      linarith
    have hlogq_pos : 0 < Real.log (n : ℝ) / q := div_pos hlog_pos hq_pos
    calc 1 / (a₀ : ℝ) ≤ 1 / (Real.log (n : ℝ) / q) := one_div_le_one_div_of_le hlogq_pos ha₀_ge
      _ = q / Real.log (n : ℝ) := by field_simp [ne_of_gt hq_pos, ne_of_gt hlog_pos]
  have hlog_η : (10 * c + 20) / Real.log (n : ℝ) ≤ η := by
    rw [div_le_iff₀ hlog_pos]; have h := (div_le_iff₀ hη0).mp hlog_ge2; linarith
  have hlog_max : max (100 * c) 100 ≤ Real.log (n : ℝ) := by
    rw [max_le_iff]; constructor <;> linarith
  exact tiltedPMF_tail_sandwich hc hη0 hη1 hlog_max hlog_η hν ha₀_le hat_leM ha₀_le_at
    hinc hdec ha₀_lo ha₀_hi hinv_a₀ hu_lo hu_hi hwa₀_lo hwa₀_hi

/-- Modular helper: verifies the LCLT shift condition `|(n - a) - (k - 1) * s| ≤ 10^{-21} * √(k - 1) * σ₀`. -/
private lemma lclt_shift_bound_na {c : ℝ} {n k a : ℕ}
    (hc : 0 < c) (hn1000 : 1000 ≤ n) (hk100 : 100 ≤ k) (han : a ≤ n)
    (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2)
    (hdiff_lo : (2 / (-Real.log (1 - c / Real.log (n : ℝ))))
        * (1 - (18 * c + 70) / Real.log (n : ℝ)) ≤ (a : ℝ) - (n : ℝ) / (k : ℝ))
    (hdiff_hi : (a : ℝ) - (n : ℝ) / (k : ℝ)
        ≤ (2 / (-Real.log (1 - c / Real.log (n : ℝ)))) * (1 + (18 * c + 70) / Real.log (n : ℝ)))
    (hlog3_lt : (Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) < c / (10 : ℝ) ^ 25) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    |((n - a : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ))|
      ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt ((k - 1 : ℕ) : ℝ) * (1 / Real.sqrt q) := by
  intro q
  set p := c / Real.log (n : ℝ)
  set s := (n : ℝ) / (k : ℝ)
  set σ₀ := 1 / Real.sqrt q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
  have hsub_eq : ((n - a : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) * s = s - (a : ℝ) := by
    rw [Nat.cast_sub han, Nat.cast_sub (by omega), Nat.cast_one]
    have hcan : (k : ℝ) * s = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hk_pos.ne'
    linarith
  rw [hsub_eq, abs_sub_comm]
  have h18_half : (18 * c + 70) / Real.log (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hlog_pos]; linarith
  have habs_le : |(a : ℝ) - s| ≤ (3 / c) * Real.log (n : ℝ) := by
    have h2q : 2 / q ≤ (2 / c) * Real.log (n : ℝ) := by
      calc 2 / q ≤ 2 / p := div_le_div_of_nonneg_left (by norm_num) hp_pos hq_lo
        _ = (2 / c) * Real.log (n : ℝ) := by dsimp only [p]; field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
    have hdiff_lo' : (2 / q) * (1 - (18 * c + 70) / Real.log (n : ℝ)) ≤ (a : ℝ) - s := hdiff_lo
    have hdiff_hi' : (a : ℝ) - s ≤ (2 / q) * (1 + (18 * c + 70) / Real.log (n : ℝ)) := hdiff_hi
    have hpos_diff : 0 ≤ (a : ℝ) - s := by
      have h1 : (2 / q) * (1 / 2 : ℝ) ≤ (2 / q) * (1 - (18 * c + 70) / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : (0 : ℝ) < (2 / q) * (1 / 2) := by positivity
      linarith
    rw [abs_of_nonneg hpos_diff]
    have h1 : (2 / q) * (1 + (18 * c + 70) / Real.log (n : ℝ)) ≤ (2 / q) * (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 / q) * (3 / 2 : ℝ) ≤ (2 / c) * Real.log (n : ℝ) * (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right h2q (by norm_num)
    have hrew : (2 / c) * Real.log (n : ℝ) * (3 / 2 : ℝ) = (3 / c) * Real.log (n : ℝ) := by ring
    linarith
  have hkm1_ge : (n : ℝ) / ((3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ ((k - 1 : ℕ) : ℝ) := by
    have hk_ge : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hcan : s * (k : ℝ) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hk_pos.ne'
      have := mul_le_mul_of_nonneg_right hs_hi hk_pos.le
      linarith
    have hkm1_half : (k : ℝ) * (2.3 / 3) ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hk_ge100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
      linarith
    have hmul := mul_le_mul_of_nonneg_right hk_ge (by norm_num : (0 : ℝ) ≤ 2.3 / 3)
    have hcan : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) * (2.3 / 3)
        = (n : ℝ) / ((3 / c) * (Real.log (n : ℝ)) ^ 2) := by
      field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
    linarith
  have hsq_km1_σ : Real.sqrt (n : ℝ) / (3 * Real.log (n : ℝ)) ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀ := by
    have hσ_ge : Real.sqrt (Real.log (n : ℝ) / (2 * c)) ≤ σ₀ := by
      dsimp only [σ₀]
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      refine Real.sqrt_le_sqrt ?_
      calc Real.log (n : ℝ) / (2 * c) = 1 / (2 * p) := by dsimp only [p]; field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
        _ ≤ 1 / q := one_div_le_one_div_of_le hq_pos hq_le2p
    have hprod_ge : (n : ℝ) / (6 * (Real.log (n : ℝ))) ≤ ((k - 1 : ℕ) : ℝ) * (Real.log (n : ℝ) / (2 * c)) := by
      have := mul_le_mul_of_nonneg_right hkm1_ge (by positivity : (0 : ℝ) ≤ Real.log (n : ℝ) / (2 * c))
      have hcan : (n : ℝ) / ((3 / c) * (Real.log (n : ℝ)) ^ 2) * (Real.log (n : ℝ) / (2 * c))
          = (n : ℝ) / (6 * Real.log (n : ℝ)) := by
        field_simp [ne_of_gt hc, ne_of_gt hlog_pos]; ring
      linarith
    have hsq1 : Real.sqrt ((n : ℝ) / (6 * Real.log (n : ℝ)))
        ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (Real.log (n : ℝ) / (2 * c)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hprod_ge
    have hsq_step : Real.sqrt ((n : ℝ) / (6 * Real.log (n : ℝ))) ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀ :=
      le_trans hsq1 (mul_le_mul_of_nonneg_left hσ_ge (Real.sqrt_nonneg _))
    have hsq_div : Real.sqrt (n : ℝ) / (3 * Real.log (n : ℝ))
        ≤ Real.sqrt ((n : ℝ) / (6 * Real.log (n : ℝ))) := by
      rw [Real.sqrt_div hn_pos.le]
      have hsq6 : Real.sqrt (6 * Real.log (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        rw [Real.sqrt_le_iff]; constructor; positivity
        have h1 : (10 : ℝ) ≤ Real.log (n : ℝ) := by linarith
        nlinarith only [h1]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsq6
    linarith
  have hfin : (3 / c) * Real.log (n : ℝ) ≤ (1 / (10 : ℝ) ^ 21) * (Real.sqrt (n : ℝ) / (3 * Real.log (n : ℝ))) := by
    have h1 : (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤ c / (10 : ℝ) ^ 25 := by
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
      have h23 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
        calc (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlog1 (sq_nonneg _)
          _ = (Real.log (n : ℝ)) ^ 3 := by ring
      exact le_trans (div_le_div_of_nonneg_right h23 (Real.sqrt_nonneg _)) hlog3_lt.le
    have h2 := (div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp h1
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hrew1 : (3 / c) * Real.log (n : ℝ) * (3 * Real.log (n : ℝ)) = 9 / c * (Real.log (n : ℝ)) ^ 2 := by ring
    rw [hrew1]
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 9 / c)
    have hcan : 9 / c * (c / (10 : ℝ) ^ 25 * Real.sqrt (n : ℝ))
        = (9 / (10 : ℝ) ^ 25) * Real.sqrt (n : ℝ) := by field_simp [ne_of_gt hc]
    have hcoef : (9 / (10 : ℝ) ^ 25 : ℝ) ≤ 1 / (10 : ℝ) ^ 21 := by norm_num
    have hmul2 := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg (n : ℝ))
    linarith
  have hmul_fin := mul_le_mul_of_nonneg_left hsq_km1_σ (by positivity : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 21)
  linarith

/-- Modular helper: upper-bounds `tiltedZ n ν₀ q ≤ exp ((25 / c) * (log n)^3)`. -/
private lemma tiltedZ_exp_cube_bound {c : ℝ} {n k₀ a₀ : ℕ} {ν₀ : ℝ}
    (hc0 : 0 < c) (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hq_pos : 0 < -Real.log (1 - c / Real.log (n : ℝ)))
    (hν₀_pos : 0 < ν₀) (ha₀_lt_n : a₀ < n)
    (hdec : ∀ j, a₀ ≤ j → j < n → tiltedWeight ν₀ (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1)
      ≤ tiltedWeight ν₀ (-Real.log (1 - c / Real.log (n : ℝ))) j)
    (hs_hi : (n : ℝ) / (k₀ : ℝ) ≤ (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2)
    (hZ_hi : tiltedZ n ν₀ (-Real.log (1 - c / Real.log (n : ℝ)))
      ≤ 12 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ))))
          * tiltedWeight ν₀ (-Real.log (1 - c / Real.log (n : ℝ))) a₀)
    (hgap : |(n : ℝ) / (k₀ : ℝ) - (a₀ : ℝ)|
      ≤ 240 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ))))) :
    tiltedZ n ν₀ (-Real.log (1 - c / Real.log (n : ℝ)))
      ≤ Real.exp ((25 / c) * (Real.log (n : ℝ)) ^ 3) := by
  set p := c / Real.log (n : ℝ)
  set q := -Real.log (1 - p)
  set σ₀ := 1 / Real.sqrt q
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  have hσ_le : σ₀ ≤ 2 * (Real.log (n : ℝ) / c) := by
    have h1 : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
      rw [hσ₀_sq]
      calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
        _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
    have h2 : σ₀ ≤ σ₀ ^ 2 + 1 := by nlinarith only [sq_nonneg (σ₀ - 1)]
    have h3 : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
    linarith
  have hstep_mode : Real.log ν₀ - Real.log ((a₀ + 1 : ℕ) : ℝ) - q * (a₀ : ℝ) ≤ 0 := by
    rw [← log_tiltedWeight_step hν₀_pos q a₀]
    linarith [Real.log_le_log (tiltedWeight_pos hν₀_pos q (a₀ + 1)) (hdec a₀ le_rfl ha₀_lt_n)]
  have ha₀_ub : (a₀ : ℝ) ≤ (3 / c) * (Real.log (n : ℝ)) ^ 2 := by
    have h240_le : 240 * σ₀ ≤ (0.7 / c) * (Real.log (n : ℝ)) ^ 2 := by
      have h2 : 240 * σ₀ ≤ 480 * (Real.log (n : ℝ) / c) := by linarith
      have hrew : (0.7 / c) * (Real.log (n : ℝ)) ^ 2 = 0.7 * Real.log (n : ℝ) * (Real.log (n : ℝ) / c) := by ring
      rw [hrew]
      have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
      nlinarith only [h2, hlog_ge1, hc0, hnn]
    have hgap' : |(n : ℝ) / (k₀ : ℝ) - (a₀ : ℝ)| ≤ 240 * σ₀ := hgap
    have h3rew : (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (0.7 / c) * (Real.log (n : ℝ)) ^ 2
        = (3 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
    linarith [(abs_le.mp hgap').1]
  have hqa₀_le : q * (a₀ : ℝ) ≤ 6 * Real.log (n : ℝ) := by
    have hq_2c : q ≤ 2 * c / Real.log (n : ℝ) := by
      dsimp only [p] at hq_le2p; rwa [mul_div_assoc'] at hq_le2p
    have hmul := mul_le_mul hq_2c ha₀_ub (Nat.cast_nonneg a₀) (by positivity)
    have hcan : 2 * c / Real.log (n : ℝ) * (3 / c * (Real.log (n : ℝ)) ^ 2) = 6 * Real.log (n : ℝ) := by
      field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]; ring
    linarith
  have hlog_w : Real.log (tiltedWeight ν₀ q a₀) ≤ (21 / c) * (Real.log (n : ℝ)) ^ 3 := by
    rw [log_tiltedWeight hν₀_pos q a₀]
    have hlog_fac_nn : 0 ≤ Real.log (a₀.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos a₀)
    have hqch_nn : 0 ≤ q * ((a₀.choose 2 : ℕ) : ℝ) := by positivity
    have hlog_a1 : Real.log ((a₀ + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a₀ + 1 ≤ n))
    have hlog_ν : Real.log ν₀ ≤ 7 * Real.log (n : ℝ) := by linarith
    have hcan : (3 / c) * (Real.log (n : ℝ)) ^ 2 * (7 * Real.log (n : ℝ)) = (21 / c) * (Real.log (n : ℝ)) ^ 3 := by ring
    have hmul2 : (a₀ : ℝ) * Real.log ν₀ ≤ (3 / c) * (Real.log (n : ℝ)) ^ 2 * (7 * Real.log (n : ℝ)) := by
      by_cases hln : 0 ≤ Real.log ν₀
      · exact mul_le_mul ha₀_ub hlog_ν hln (by positivity)
      · push Not at hln
        have hL : (a₀ : ℝ) * Real.log ν₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a₀) hln.le
        have hR : 0 ≤ (3 / c) * (Real.log (n : ℝ)) ^ 2 * (7 * Real.log (n : ℝ)) := by positivity
        linarith
    linarith
  have h12σ_le : 12 * σ₀ ≤ Real.exp ((4 / c) * (Real.log (n : ℝ)) ^ 3) := by
    have h1 : 12 * σ₀ ≤ 24 * (Real.log (n : ℝ) / c) := by linarith
    have h2 : 24 * (Real.log (n : ℝ) / c) ≤ (4 / c) * (Real.log (n : ℝ)) ^ 3 := by
      have hrew : (4 / c) * (Real.log (n : ℝ)) ^ 3 = 4 * (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ) / c) := by ring
      rw [hrew]
      have hlog2 : 100 ≤ (Real.log (n : ℝ)) ^ 2 := by
        have : 10 ≤ Real.log (n : ℝ) := by linarith
        nlinarith only [this]
      have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
      nlinarith only [hlog2, hnn]
    linarith [Real.add_one_le_exp ((4 / c) * (Real.log (n : ℝ)) ^ 3)]
  calc
    tiltedZ n ν₀ q ≤ 12 * σ₀ * tiltedWeight ν₀ q a₀ := hZ_hi
    _ ≤ Real.exp ((4 / c) * (Real.log (n : ℝ)) ^ 3) * Real.exp ((21 / c) * (Real.log (n : ℝ)) ^ 3) := by
          refine mul_le_mul h12σ_le ?_ (tiltedWeight_pos hν₀_pos q a₀).le (Real.exp_pos _).le
          rw [← Real.exp_log (tiltedWeight_pos hν₀_pos q a₀)]
          exact Real.exp_le_exp.mpr hlog_w
    _ = Real.exp ((25 / c) * (Real.log (n : ℝ)) ^ 3) := by rw [← Real.exp_add]; congr 1; ring

theorem gnmProb_compl {n m : ℕ} (hm : m ≤ n.choose 2) (E : SimpleGraph (Fin n) → Prop) :
    gnmProb n m (fun G => ¬ E G) = 1 - gnmProb n m E := by
  have h1 : gnmProb n m (fun G => ¬ E G) + gnmProb n m E = gnmProb n m (fun _ => True) := by
    rw [gnmProb_eq_exp_indicator, gnmProb_eq_exp_indicator, gnmProb_eq_exp_indicator]
    unfold gnmExp
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun G _ => by by_cases h : E G <;> simp [h]
  rw [gnmProb_univ hm] at h1
  linarith

/-! ### Part 3: End-to-End Theorem 1.3(3) — Exact Emergence of `α_+`-Classes at `c* = 2` -/

/-- Modular algebraic envelope helper for `expectedClassCount_alphaPlus_bounds_eventually`. -/
private lemma expectedClassCount_rpow_envelope_helper {c δ η σ₀ k_r w_a rat : ℝ} {n : ℕ}
    (hc : 0 < c) (_hδ : 0 < δ) (hη0 : 0 < η) (hη_cδ : 10 * η / c ≤ δ / 2)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hlog3_rmul : (Real.log (n : ℝ)) ^ 3 ≤ c ^ 2 / ((10 : ℝ) ^ 14 * (c + 1)) * (n : ℝ) ^ (δ / 2))
    (hσ₀_pos : 0 < σ₀) (hσ₀_le_log : σ₀ ≤ 2 * (Real.log (n : ℝ) / c))
    (hk_lo_n : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ k_r)
    (hk_hi_n : k_r ≤ (n : ℝ) / ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))
    (hw_nn : 0 ≤ w_a)
    (hw_lo : (1 / (12 * σ₀)) * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)) ≤ w_a)
    (hw_hi : w_a ≤ Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ)))
    (hrat_lo : 1 / (2 * (10 : ℝ) ^ 10) ≤ rat) (hrat_hi : rat ≤ 4 * (10 : ℝ) ^ 10) :
    (n : ℝ) ^ (1 - 2 / c - δ) ≤ k_r * w_a * rat ∧ k_r * w_a * rat ≤ (n : ℝ) ^ (1 - 2 / c + δ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnd2_pos : 0 < (n : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hn_pos _
  have hk_nn : 0 ≤ k_r := le_trans (by positivity) hk_lo_n
  constructor
  · have hprod_lo :
        ((n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2))
            * ((1 / (12 * σ₀)) * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)))
            * (1 / (2 * (10 : ℝ) ^ 10))
          ≤ k_r * w_a * rat :=
      mul_le_mul (mul_le_mul hk_lo_n hw_lo (by positivity) (by positivity))
        hrat_lo (by positivity) (mul_nonneg hk_nn hw_nn)
    refine le_trans ?_ hprod_lo
    have hden_le : (2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * σ₀) * (2 * (10 : ℝ) ^ 10)
        ≤ (n : ℝ) ^ (δ / 2) := by
      have h1 : (2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * σ₀) * (2 * (10 : ℝ) ^ 10)
          ≤ (2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * (2 * (Real.log (n : ℝ) / c))) * (2 * (10 : ℝ) ^ 10) := by
        have h12σ : 12 * σ₀ ≤ 12 * (2 * (Real.log (n : ℝ) / c)) := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h12σ (by positivity)) (by positivity)
      have h2 : (2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * (2 * (Real.log (n : ℝ) / c))) * (2 * (10 : ℝ) ^ 10)
          = (110.4 * (10 : ℝ) ^ 10 / c ^ 2) * (Real.log (n : ℝ)) ^ 3 := by ring
      have h3 := mul_le_mul_of_nonneg_left hlog3_rmul (by positivity : (0 : ℝ) ≤ 110.4 * (10 : ℝ) ^ 10 / c ^ 2)
      have h4 : (110.4 * (10 : ℝ) ^ 10 / c ^ 2) * (c ^ 2 / ((10 : ℝ) ^ 14 * (c + 1)) * (n : ℝ) ^ (δ / 2))
          = (110.4 / (10000 * (c + 1))) * (n : ℝ) ^ (δ / 2) := by
        field_simp [ne_of_gt hc, ne_of_gt (by linarith : 0 < c + 1)]; norm_num
      have h5 : 110.4 / (10000 * (c + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h6 : (110.4 / (10000 * (c + 1))) * (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ (δ / 2) := by
        have := mul_le_mul_of_nonneg_right h5 hnd2_pos.le; linarith
      linarith
    have hexp_ge : (n : ℝ) ^ (-(2 / c) - δ / 2)
        ≤ Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hcoef : -(2 / c) - δ / 2 ≤ -(2 / c) * (1 + 5 * η) := by
        have hrew : -(2 / c) * (1 + 5 * η) = -(2 / c) - 10 * η / c := by ring
        linarith
      have := mul_le_mul_of_nonneg_right hcoef hlog_pos.le
      linarith
    have hdiv_ge : (n : ℝ) / (n : ℝ) ^ (δ / 2)
        ≤ (n : ℝ) / ((2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * σ₀) * (2 * (10 : ℝ) ^ 10)) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_le
    have hrew_prod :
        ((n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2))
            * ((1 / (12 * σ₀)) * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)))
            * (1 / (2 * (10 : ℝ) ^ 10))
          = ((n : ℝ) / ((2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * σ₀) * (2 * (10 : ℝ) ^ 10)))
              * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)) := by ring
    rw [hrew_prod]
    calc
      (n : ℝ) ^ (1 - 2 / c - δ)
          = ((n : ℝ) / (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ (-(2 / c) - δ / 2) := by
            have hsp : (1 - 2 / c - δ : ℝ) = (1 - δ / 2) + (-(2 / c) - δ / 2) := by ring
            rw [hsp, Real.rpow_add hn_pos, Real.rpow_sub hn_pos, Real.rpow_one]
      _ ≤ ((n : ℝ) / ((2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * σ₀) * (2 * (10 : ℝ) ^ 10)))
            * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)) :=
          mul_le_mul hdiv_ge hexp_ge (by positivity) (by positivity)
  · have hprod_hi :
        k_r * w_a * rat
          ≤ ((n : ℝ) / ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))
              * Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ))
              * (4 * (10 : ℝ) ^ 10) :=
      mul_le_mul (mul_le_mul hk_hi_n hw_hi hw_nn (by positivity))
        hrat_hi (by positivity) (by positivity)
    refine le_trans hprod_hi ?_
    have hcoef_le : (4 * (10 : ℝ) ^ 10) / ((1.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) ^ (δ / 2) := by
      have hc_log3 : (1000 * c) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
        have h1 : 1000 * c ≤ Real.log (n : ℝ) := by linarith
        have h2 : (1000 * c) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
        have h3 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
          calc (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog1 (sq_nonneg _)
            _ = (Real.log (n : ℝ)) ^ 3 := by ring
        linarith
      have hnd2_ge : (10 : ℝ) ^ 14 ≤ (n : ℝ) ^ (δ / 2) := by
        have h1 : (1000 * c) ^ 2 ≤ c ^ 2 / ((10 : ℝ) ^ 14 * (c + 1)) * (n : ℝ) ^ (δ / 2) :=
          le_trans hc_log3 hlog3_rmul
        have hrew : (1000 * c) ^ 2 = c ^ 2 * (10 : ℝ) ^ 6 := by ring
        have hrew2 : c ^ 2 / ((10 : ℝ) ^ 14 * (c + 1)) * (n : ℝ) ^ (δ / 2)
            = c ^ 2 * ((n : ℝ) ^ (δ / 2) / ((10 : ℝ) ^ 14 * (c + 1))) := by ring
        rw [hrew, hrew2] at h1
        have h2 := (mul_le_mul_iff_right₀ (pow_pos hc 2)).mp h1
        have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 14 * (c + 1))).mp h2
        have hc1 : (1 : ℝ) ≤ c + 1 := by linarith
        nlinarith only [h3, hc1]
      have hclog : c / (Real.log (n : ℝ)) ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hlog_pos 2)]
        have h1 : c ≤ Real.log (n : ℝ) := by linarith
        have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
        nlinarith only [h1, h2, hc]
      have hrew : (4 * (10 : ℝ) ^ 10) / ((1.3 / c) * (Real.log (n : ℝ)) ^ 2)
          = (4 * (10 : ℝ) ^ 10 / 1.3) * (c / (Real.log (n : ℝ)) ^ 2) := by
        field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
      rw [hrew]
      have hstep : (4 * (10 : ℝ) ^ 10 / 1.3) * (c / (Real.log (n : ℝ)) ^ 2) ≤ 4 * (10 : ℝ) ^ 10 / 1.3 * 1 :=
        mul_le_mul_of_nonneg_left hclog (by positivity)
      linarith
    have hexp_le : Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ))
        ≤ (n : ℝ) ^ (-(2 / c) + δ / 2) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hcoef : -(2 / c) * (1 - 3 * η) ≤ -(2 / c) + δ / 2 := by
        have hrew : -(2 / c) * (1 - 3 * η) = -(2 / c) + 6 * η / c := by ring
        have h6 : 6 * η / c ≤ 10 * η / c := div_le_div_of_nonneg_right (by linarith) hc.le
        linarith
      have := mul_le_mul_of_nonneg_right hcoef hlog_pos.le
      linarith
    have hrew_prod :
        ((n : ℝ) / ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))
            * Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ))
            * (4 * (10 : ℝ) ^ 10)
          = (n : ℝ) * ((4 * (10 : ℝ) ^ 10) / ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))
              * Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ)) := by ring
    rw [hrew_prod]
    calc
      (n : ℝ) * ((4 * (10 : ℝ) ^ 10) / ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))
          * Real.exp (-(2 / c) * (1 - 3 * η) * Real.log (n : ℝ))
        ≤ (n : ℝ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(2 / c) + δ / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcoef_le hn_pos.le) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = (n : ℝ) ^ (1 - 2 / c + δ) := by
          symm
          have hsp : (1 - 2 / c + δ : ℝ) = 1 + (δ / 2 + (-(2 / c) + δ / 2)) := by ring
          rw [hsp, Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_add hn_pos, mul_assoc]

/-- **Unified `N_{α_+}` Power-Law Envelope Across ALL `c > 0`, `k = k_base + O(1)`, and `α_+ ≤ M ≤ n`:**
For any fixed `c > 0`, `δ > 0`, offset `C_off : ℕ`, any `k n` within `C_off` of `[K_all, K_trunc]`,
and any cutoff `M n` with `alphaPlus c n ≤ M n ≤ n`, eventually
`n^{1 - 2/c - δ} ≤ expectedClassCount n (k n) (M n) (alphaPlus c n) (c / ln n) ≤ n^{1 - 2/c + δ}`. -/
theorem expectedClassCount_alphaPlus_bounds_eventually {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {C_off : ℕ} {k M : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n ∧ k₀ ≤ k n + C_off ∧ k n ≤ k₀ + C_off)
    (hM_range : ∀ᶠ n : ℕ in Filter.atTop, alphaPlus c n ≤ M n ∧ M n ≤ n) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 - 2 / c - δ)
          ≤ expectedClassCount n (k n) (M n) (alphaPlus c n) (c / Real.log (n : ℝ))
        ∧ expectedClassCount n (k n) (M n) (alphaPlus c n) (c / Real.log (n : ℝ))
          ≤ (n : ℝ) ^ (1 - 2 / c + δ) := by
  set η := min (1 / 16 : ℝ) (c * δ / 20)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 8 := le_trans (min_le_left _ _) (by norm_num)
  have hη_cδ : 10 * η / c ≤ δ / 2 := by
    have h1 : η ≤ c * δ / 20 := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 10 / c)
    have hcan : c * δ / 20 * (10 / c) = δ / 2 := by field_simp [ne_of_gt hc]; ring
    have hrew : 10 * η / c = η * (10 / c) := by ring
    linarith
  have hlog_top := tendsto_log_nat_atTop
  have hlog3_rpow := tendsto_log_pow_div_rpow_zero 3 (by positivity : (0 : ℝ) < δ / 2)
  have hlog3_sqrt := tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [offset_k_asymptotics_eventually hc hk_near,
    alphaPlus_asymptotics_eventually hc,
    hM_range,
    Filter.eventually_ge_atTop 1000,
    hlog_top.eventually (Filter.eventually_ge_atTop
      (max (1000 * c + 1000) (max ((40 * c + 200) / η) ((120000 : ℝ) * c / η ^ 2)))),
    hlog3_rpow.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c ^ 2 / ((10 : ℝ) ^ 14 * (c + 1)))),
    hlog3_sqrt.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c / (10 : ℝ) ^ 25))]
    with n hkn hasym hM_rng hn1000 hlog_big hlog3_rsm hlog3_sm
  rcases hkn with ⟨hp_pos, hp_half, hq_pos, hq_small, hk_big, hk_le_n, hs_lo, hs_hi,
    _hbal, hdiff_lo, hdiff_hi, hhigh_k, hhigh_km1⟩
  rcases hasym with ⟨_, _, ha_ge2, h2a_le_n, _, _, _, _, _⟩
  set p := c / Real.log (n : ℝ)
  set q := -Real.log (1 - p)
  set σ₀ := 1 / Real.sqrt q
  set s := (n : ℝ) / (k n : ℝ)
  set a := alphaPlus c n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlog_ge2 : (40 * c + 200) / η ≤ Real.log (n : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_big)
  have hlog_ge3 : (120000 : ℝ) * c / η ^ 2 ≤ Real.log (n : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_big)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq1 : q ≤ 1 / 10000 := le_trans hq_small (by norm_num)
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  obtain ⟨ν, hν_pos, hν_mean, a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi, _hZ_lo, _hZ_hi,
    hwa₀_lo, hwa₀_hi, hgap_s_a₀⟩ :=
    tilted_saddle_package hc hlog_ge1 hp_pos hq_pos hq_small hM_rng.1 hs_lo hdiff_lo
  have hsand := tiltedPMF_alphaPlus_offset_sandwich (add1 := 0) hc hη0 hη1 (by omega)
    hlog_ge1 hlog_ge2 hlog_ge3 hp_pos hp_half hq_pos hν_pos ha₀_le (by simpa using hM_rng.1)
    hinc hdec ha₀_lo ha₀_hi hs_lo hdiff_lo hdiff_hi hwa₀_lo hwa₀_hi hgap_s_a₀
  simp only [Nat.add_zero] at hsand
  have hshift_n : |(n : ℝ) - (k n : ℝ) * finMean (M n) (tiltedPMF (M n) ν q)|
      ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt (k n : ℝ) * σ₀ := by
    rw [hν_mean]
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by positivity
    have hcan : (k n : ℝ) * s = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hk_pos.ne'
    rw [hcan, sub_self, abs_zero]; positivity
  have hlog3_lt : (Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) < c / (10 : ℝ) ^ 25 := by
    have hn_half : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlog3_sm
    rwa [hn_half] at hlog3_sm
  have hshift_na : |((n - a : ℕ) : ℝ) - ((k n - 1 : ℕ) : ℝ) * finMean (M n) (tiltedPMF (M n) ν q)|
      ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀ := by
    rw [hν_mean]
    exact lclt_shift_bound_na hc hn1000 (by omega) (by omega) hlog_ge1 hp_pos hp_half
      hs_hi hdiff_lo hdiff_hi hlog3_lt
  have hup_k := tiltedPMF_lclt_upper (k := k n) (by omega) hν_pos hq_pos hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi n
  have hlo_k := tiltedPMF_lclt_lower (k := k n) (by omega) hν_pos hq_pos hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi hhigh_k hshift_n
  have hup_km1 := tiltedPMF_lclt_upper (k := k n - 1) (by omega) hν_pos hq_pos hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi (n - a)
  have hlo_km1 := tiltedPMF_lclt_lower (k := k n - 1) (by omega) hν_pos hq_pos hq1 ha₀_le hinc hdec ha₀_lo ha₀_hi hhigh_km1 hshift_na
  have hsk_pos : 0 < Real.sqrt (k n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hskm1_pos : 0 < Real.sqrt ((k n - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsk_le : Real.sqrt ((k n - 1 : ℕ) : ℝ) ≤ Real.sqrt (k n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (k n) 1)
  have hsk_half : Real.sqrt (k n : ℝ) / 2 ≤ Real.sqrt ((k n - 1 : ℕ) : ℝ) := by
    have h1 : (k n : ℝ) / 4 ≤ ((k n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (4 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (by omega : 4 ≤ k n)
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num] at h2
    exact h2
  have hup_k' : sumProb (M n) (k n) (tiltedPMF (M n) ν q) n ≤ 2 * (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀) := by
    have htail : (3 / 4 : ℝ) ^ (k n) ≤ (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀) := by
      rw [le_div_iff₀ (mul_pos hsk_pos hσ₀_pos)]
      have h1 : (3 / 4 : ℝ) ^ (k n) * (Real.sqrt (k n : ℝ) * σ₀)
          = Real.sqrt (k n : ℝ) * σ₀ * (3 / 4 : ℝ) ^ (k n) := by ring
      linarith
    have hsum : (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀) + (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀)
        = 2 * (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀) := by ring
    linarith
  have hup_km1' : sumProb (M n) (k n - 1) (tiltedPMF (M n) ν q) (n - a)
      ≤ 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀) := by
    have htail : (3 / 4 : ℝ) ^ (k n - 1) ≤ (10 : ℝ) ^ 7 / (Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀) := by
      rw [le_div_iff₀ (mul_pos hskm1_pos hσ₀_pos)]
      have h1 : (3 / 4 : ℝ) ^ (k n - 1) * (Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀)
          = Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀ * (3 / 4 : ℝ) ^ (k n - 1) := by ring
      linarith
    have hsum : 2 * (10 : ℝ) ^ 7 / (Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀)
        ≤ 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀) := by
      rw [div_le_div_iff₀ (mul_pos hskm1_pos hσ₀_pos) (mul_pos hsk_pos hσ₀_pos)]
      have := mul_le_mul_of_nonneg_right hsk_half hσ₀_pos.le
      linarith
    have hsum2 : (10 : ℝ) ^ 7 / (Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀)
          + (10 : ℝ) ^ 7 / (Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀)
        = 2 * (10 : ℝ) ^ 7 / (Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀) := by ring
    linarith
  have hlo_km1' : 1 / (1000 * Real.sqrt (k n : ℝ) * σ₀)
      ≤ sumProb (M n) (k n - 1) (tiltedPMF (M n) ν q) (n - a) := by
    have h1 : 1 / (1000 * Real.sqrt (k n : ℝ) * σ₀)
        ≤ 1 / (1000 * Real.sqrt ((k n - 1 : ℕ) : ℝ) * σ₀) :=
      one_div_le_one_div_of_le (by positivity) (by
        have := mul_le_mul_of_nonneg_right hsk_le hσ₀_pos.le; linarith)
    linarith
  have hsp_pos : 0 < sumProb (M n) (k n) (tiltedPMF (M n) ν q) n :=
    lt_of_lt_of_le (by positivity) hlo_k
  -- Express `expectedClassCount` via the exact tilted ratio!
  have hE_eq : expectedClassCount n (k n) (M n) a p
      = (k n : ℝ) * tiltedPMF (M n) ν q a
          * (sumProb (M n) (k n - 1) (tiltedPMF (M n) ν q) (n - a)
              / sumProb (M n) (k n) (tiltedPMF (M n) ν q) n) := by
    unfold expectedClassCount
    have hp1 : p < 1 := by linarith
    rw [gnpExp_sum_withClassCount_eq_tilted hp1 hν_pos (by omega) (by omega) hM_rng.1 (by omega),
      gnpExp_truncatedColoringCount_eq_tilted hp1 hν_pos]
    have hfac_ne : ((n.factorial : ℝ) / ν ^ n) ≠ 0 := by
      have : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      positivity
    have hZ_ne : (tiltedZ (M n) ν q) ^ (k n) ≠ 0 :=
      ne_of_gt (pow_pos (tiltedZ_pos (M n) hν_pos q) _)
    dsimp only [q] at hZ_ne hsp_pos ⊢
    field_simp [hfac_ne, hZ_ne, ne_of_gt hsp_pos]
  have hrat_lo : 1 / (2 * (10 : ℝ) ^ 10)
      ≤ sumProb (M n) (k n - 1) (tiltedPMF (M n) ν q) (n - a)
          / sumProb (M n) (k n) (tiltedPMF (M n) ν q) n := by
    rw [le_div_iff₀ hsp_pos]
    have h1 := mul_le_mul_of_nonneg_left hup_k' (by positivity : (0 : ℝ) ≤ 1 / (2 * (10 : ℝ) ^ 10))
    have hcan : 1 / (2 * (10 : ℝ) ^ 10) * (2 * (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀))
        = 1 / (1000 * Real.sqrt (k n : ℝ) * σ₀) := by
      field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]; norm_num
    linarith
  have hrat_hi : sumProb (M n) (k n - 1) (tiltedPMF (M n) ν q) (n - a)
      / sumProb (M n) (k n) (tiltedPMF (M n) ν q) n ≤ 4 * (10 : ℝ) ^ 10 := by
    rw [div_le_iff₀ hsp_pos]
    have h1 := mul_le_mul_of_nonneg_left hlo_k (by positivity : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 10)
    have hcan : 4 * (10 : ℝ) ^ 10 * (1 / (1000 * Real.sqrt (k n : ℝ) * σ₀))
        = 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k n : ℝ) * σ₀) := by
      field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]; norm_num
    linarith
  -- Bounds on `k n` and `hlog3_rsm`:
  have hlog3_rlt : (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (δ / 2) < c ^ 2 / ((10 : ℝ) ^ 14 * (c + 1)) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlog3_rsm
    exact hlog3_rsm
  have hnd2_pos : 0 < (n : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hn_pos _
  have hlog3_rmul : (Real.log (n : ℝ)) ^ 3 ≤ c ^ 2 / ((10 : ℝ) ^ 14 * (c + 1)) * (n : ℝ) ^ (δ / 2) :=
    (div_le_iff₀ hnd2_pos).mp hlog3_rlt.le
  have hk_lo_n : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have hcan : s * (k n : ℝ) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hk_pos.ne'
    have := mul_le_mul_of_nonneg_right hs_hi hk_pos.le
    linarith
  have hk_hi_n : (k n : ℝ) ≤ (n : ℝ) / ((1.3 / c) * (Real.log (n : ℝ)) ^ 2) := by
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hcan : s * (k n : ℝ) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hk_pos.ne'
    have := mul_le_mul_of_nonneg_right hs_lo hk_pos.le
    linarith
  have hσ₀_le_log : σ₀ ≤ 2 * (Real.log (n : ℝ) / c) := by
    have h1 : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
      rw [hσ₀_sq]
      calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
        _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
    have h2 : σ₀ ≤ σ₀ ^ 2 + 1 := by nlinarith only [sq_nonneg (σ₀ - 1)]
    have h3 : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith)
    linarith
  rw [hE_eq]
  exact expectedClassCount_rpow_envelope_helper hc hδ hη0 hη_cδ hn_pos hlog_ge1 hlog3_rmul
    hσ₀_pos hσ₀_le_log hk_lo_n hk_hi_n (tiltedPMF_nonneg (M n) hν_pos q a)
    hsand.1 hsand.2 hrat_lo hrat_hi

/-- **Theorem 1.3(3) Below `c* = 2` (End-to-End):**
For any `0 < c < 2`, `δ > 0`, and `k n = K_all_gnp c n + O(1)`, the expected number `N_{α_+}`
of size-`α_+` color classes in `Z_all(k)` satisfies `N_{α_+} ≤ n^{-(2/c - 1) + δ}` eventually
and `N_{α_+} → 0` as `n → ∞`. -/
theorem main_thm_1_3_part3_below {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      K_all_gnp c n ≤ k n + C_off ∧ k n ≤ K_all_gnp c n + C_off) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log (n : ℝ))
        ≤ (n : ℝ) ^ (-(2 / c - 1) + δ))
    ∧ Tendsto (fun n : ℕ => expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log (n : ℝ)))
        atTop (𝓝 0) := by
  have hk_ex : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n ∧ k₀ ≤ k n + C_off ∧ k n ≤ k₀ + C_off := by
    filter_upwards [K_thresholds_asymptotics_eventually hc0, hk_near] with n hK hn
    exact ⟨K_all_gnp c n, le_rfl, hK.2.2.2.2.2.1, hn.1, hn.2⟩
  have hM_rng : ∀ᶠ n : ℕ in Filter.atTop, alphaPlus c n ≤ n ∧ n ≤ n := by
    filter_upwards [alphaPlus_asymptotics_eventually hc0] with n ha
    exact ⟨by omega, le_rfl⟩
  have hpow : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log (n : ℝ))
        ≤ (n : ℝ) ^ (-(2 / c - 1) + δ) := by
    intro δ hδ
    filter_upwards [expectedClassCount_alphaPlus_bounds_eventually hc0 hδ hk_ex hM_rng] with n h
    have heq : 1 - 2 / c + δ = -(2 / c - 1) + δ := by ring
    simpa [heq] using h.2
  refine ⟨hpow, ?_⟩
  have hexp_pos : 0 < (2 / c - 1) / 2 := by
    have h1 : 1 < 2 / c := (one_lt_div hc0).mpr hc2
    linarith
  have hlim_top : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((2 / c - 1) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hnn : ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log (n : ℝ)) := by
    filter_upwards [K_thresholds_asymptotics_eventually hc0] with n hK
    unfold expectedClassCount
    have hp0 : 0 ≤ c / Real.log (n : ℝ) := hK.1.le
    have hp1 : c / Real.log (n : ℝ) ≤ 1 := le_trans hK.2.1 (by norm_num)
    exact div_nonneg
      (Finset.sum_nonneg fun S _ => gnpExp_nonneg hp0 hp1 fun _ => Nat.cast_nonneg _)
      (gnpExp_nonneg hp0 hp1 fun _ => Nat.cast_nonneg _)
  have hub : ∀ᶠ n : ℕ in Filter.atTop,
      expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log (n : ℝ))
        ≤ (n : ℝ) ^ (-((2 / c - 1) / 2)) := by
    filter_upwards [hpow ((2 / c - 1) / 2) hexp_pos] with n hn
    have heq : -(2 / c - 1) + (2 / c - 1) / 2 = -((2 / c - 1) / 2) := by ring
    rwa [heq] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top hnn hub

/-- **Theorem 1.3(3) Above `c* = 2` (End-to-End):**
For any `c > 2`, `δ > 0`, and `k n = K_trunc_gnp c n + O(1)`, the expected number `N_{α_+}`
of size-`α_+` color classes in `Z_{≤ α_+}(k)` satisfies
`n^{1 - 2/c - δ} ≤ N_{α_+} ≤ n^{1 - 2/c + δ}` eventually and `N_{α_+} → ∞` as `n → ∞`. -/
theorem main_thm_1_3_part3_above {c : ℝ} (hc2 : 2 < c)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 - 2 / c - δ)
          ≤ expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ))
        ∧ expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ))
          ≤ (n : ℝ) ^ (1 - 2 / c + δ))
    ∧ Tendsto (fun n : ℕ =>
        expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ)))
        atTop atTop := by
  have hc0 : 0 < c := by linarith
  have hk_ex : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n ∧ k₀ ≤ k n + C_off ∧ k n ≤ k₀ + C_off := by
    filter_upwards [K_thresholds_asymptotics_eventually hc0, hk_near] with n hK hn
    exact ⟨K_trunc_gnp c n, hK.2.2.2.2.2.1, le_rfl, hn.1, hn.2⟩
  have hM_rng : ∀ᶠ n : ℕ in Filter.atTop, alphaPlus c n ≤ alphaPlus c n ∧ alphaPlus c n ≤ n := by
    filter_upwards [alphaPlus_asymptotics_eventually hc0] with n ha
    exact ⟨le_rfl, by omega⟩
  have hpow : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 - 2 / c - δ)
          ≤ expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ))
        ∧ expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ))
          ≤ (n : ℝ) ^ (1 - 2 / c + δ) := fun δ hδ =>
    expectedClassCount_alphaPlus_bounds_eventually hc0 hδ hk_ex hM_rng
  refine ⟨hpow, ?_⟩
  have hexp_pos : 0 < (1 - 2 / c) / 2 := by
    have h1 : 2 / c < 1 := (div_lt_one hc0).mpr hc2
    linarith
  have hlim_top : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 - 2 / c) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlim_top
  filter_upwards [hpow ((1 - 2 / c) / 2) hexp_pos] with n hn
  have heq : 1 - 2 / c - (1 - 2 / c) / 2 = (1 - 2 / c) / 2 := by ring
  simpa [heq] using hn.1

/-! ### Part 4: End-to-End Theorem 1.3(4) — Harris–FKG Variance Explosion of `Z_{≤ α_+}` in `G(n, p)` -/

/-- Exact scale invariance of the normalized variance `Var(f / C) / E[f / C]^2 = Var(f) / E[f]^2`
for any `C ≠ 0` (used to divide ordered colorings by `k!`). -/
theorem gnpVar_div_exp_sq_div_const {n : ℕ} (p : ℝ) {C : ℝ} (hC : C ≠ 0)
    (f : SimpleGraph (Fin n) → ℝ) :
    gnpVar n p (fun G => f G / C) / (gnpExp n p (fun G => f G / C)) ^ 2
      = gnpVar n p f / (gnpExp n p f) ^ 2 := by
  have hexp1 : gnpExp n p (fun G => f G / C) = gnpExp n p f / C := gnpExp_div_const p C f
  have hvar : gnpVar n p (fun G => f G / C) = gnpVar n p f / C ^ 2 := by
    unfold gnpVar gnpCov
    have hsq : gnpExp n p (fun G => (f G / C - gnpExp n p (fun H => f H / C))
          * (f G / C - gnpExp n p (fun H => f H / C)))
        = gnpExp n p (fun G => ((f G - gnpExp n p f) * (f G - gnpExp n p f)) / C ^ 2) := by
      congr 1; funext G; rw [hexp1]; field_simp [hC]
    rw [hsq, gnpExp_div_const]
  rw [hvar, hexp1, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hC)]

/-- **Theorem 1.3(4) General Harris–FKG Variance Ratio Lower Bound (`c > 2`, End-to-End):**
In `G(n, c / ln n)` at `k n = K_trunc_gnp c n + O(1)`, letting
`Z_{≤ α_+}(G) := truncatedColoringCount G (k n) (alphaPlus c n) / (k n)!`:
1. For every `δ > 0`, eventually
   `(1 - δ) * N_{α_+}^2 / E[I_{α_+}] ≤ Var(Z_{≤ α_+}) / E[Z_{≤ α_+}]^2`.
2. For every `δ > 0`, eventually
   `n^{2 - 4/c - δ} / E[I_{α_+}] ≤ Var(Z_{≤ α_+}) / E[Z_{≤ α_+}]^2`. -/
theorem main_thm_1_3_part4_ratio_gnp {c : ℝ} (hc2 : 2 < c)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      let N := expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) p
      (1 - δ) * N ^ 2 / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2)
    ∧ (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      (n : ℝ) ^ (2 - 4 / c - δ) / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) := by
  have hc0 : 0 < c := by linarith
  have hpart3 := (main_thm_1_3_part3_above hc2 hk_near).1
  have hvar_lim := tendsto_gnpVar_div_gnpExp_indepSetCount_alphaPlus hc0
  have hratio_fn : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      let N := expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) p
      (1 - δ) * N ^ 2 / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ))
        ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2 := by
    intro δ hδ
    set ε := min (δ / 4) (1 / 4 : ℝ)
    have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε_le : ε ≤ 1 / 4 := min_le_right _ _
    have hε_δ : 4 * ε ≤ δ := by have := min_le_left (δ / 4) (1 / 4 : ℝ); linarith
    have hpow_neg : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring] using h
    have hk_ex : ∀ᶠ n : ℕ in Filter.atTop,
        ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n ∧ k₀ ≤ k n + C_off ∧ k n ≤ k₀ + C_off := by
      filter_upwards [K_thresholds_asymptotics_eventually hc0, hk_near] with n hK hn
      exact ⟨K_trunc_gnp c n, hK.2.2.2.2.2.1, le_rfl, hn.1, hn.2⟩
    filter_upwards [offset_k_asymptotics_eventually hc0 hk_ex,
      alphaPlus_asymptotics_eventually hc0,
      alphaPlus_spec_eventually hc0,
      (tendsto_omegaSeq_atTop hc0).eventually_gt_atTop 2,
      tendsto_log_nat_atTop.eventually (Filter.eventually_ge_atTop (1000 * c + 1000)),
      hvar_lim.eventually (Metric.ball_mem_nhds 1 hε0),
      hpow_neg.eventually (Metric.ball_mem_nhds 0 hε0),
      Filter.eventually_ge_atTop 1000]
      with n hkn hasym hspec hω2 hlog_ge hvr hpn hn1000
    rcases hkn with ⟨hp_pos, hp_half, hq_pos, hq_small, hk_big, hk_le_n, _, _, _, hdiff_lo, _, _, _⟩
    rcases hasym with ⟨_, _, ha_ge2, h2a_le_n, hqp_a_lo, _, _, _, _⟩
    set p := c / Real.log (n : ℝ)
    set a := alphaPlus c n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1p_pos : 0 < 1 - p := by linarith
    have hp1 : p ≤ 1 := by linarith
    have hEa_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) :=
      lt_of_lt_of_le (inv_pos.mpr (by linarith)) hspec.2.1
    have hvr_abs : |gnpVar n p (fun G => (indepSetCount G a : ℝ))
        / gnpExp n p (fun G => (indepSetCount G a : ℝ)) - 1| < ε := by
      simpa [Real.dist_eq] using hvr
    have hVarI_lo : (1 - ε) * gnpExp n p (fun G => (indepSetCount G a : ℝ))
        ≤ gnpVar n p (fun G => (indepSetCount G a : ℝ)) := by
      have h1 := (abs_lt.mp hvr_abs).1
      exact (le_div_iff₀ hEa_pos).mp (by linarith)
    have hVarI_hi : gnpVar n p (fun G => (indepSetCount G a : ℝ))
        ≤ (1 + ε) * gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
      have h1 := (abs_lt.mp hvr_abs).2
      exact (div_le_iff₀ hEa_pos).mp (by linarith)
    have hVarI_pos : 0 < gnpVar n p (fun G => (indepSetCount G a : ℝ)) :=
      lt_of_lt_of_le (mul_pos (by linarith) hEa_pos) hVarI_lo
    -- `E[Y_{≤ a}(k)] > 0` via `Z_trunc_gnp_ge_equitable`!
    have hEZ_pos : 0 < gnpExp n p (fun G => (truncatedColoringCount G (k n) a : ℝ)) := by
      have ha_div : n / k n + 1 ≤ a := by
        have h1 : ((n / k n : ℕ) : ℝ) ≤ (n : ℝ) / (k n : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n (k n)
        have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
        have hfrac : (18 * c + 70) / Real.log (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hlog_pos]; linarith
        have h2q : 2 ≤ 2 / (-Real.log (1 - p)) := by
          rw [le_div_iff₀ hq_pos]
          have : -Real.log (1 - p) ≤ 1 := le_trans hq_small (by norm_num)
          linarith
        have hmul := mul_le_mul h2q (by linarith : (1 / 2 : ℝ) ≤ 1 - (18 * c + 70) / Real.log (n : ℝ))
          (by norm_num) (by positivity)
        have hdiff_lo' : (2 / (-Real.log (1 - p))) * (1 - (18 * c + 70) / Real.log (n : ℝ))
            ≤ (a : ℝ) - (n : ℝ) / (k n : ℝ) := hdiff_lo
        have hreal : ((n / k n + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith
        exact_mod_cast hreal
      have hge := Z_trunc_gnp_ge_equitable (by omega) (by omega) hk_le_n ha_div hp_pos.le (by linarith)
      rw [Z_trunc_gnp_eq_div_factorial] at hge
      have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpos : 0 < gnpExp n p (fun G => (truncatedColoringCount G (k n) a : ℝ)) / ((k n).factorial : ℝ) :=
        lt_of_lt_of_le (Real.exp_pos _) hge
      exact (div_pos_iff_of_pos_right hfac_pos).mp hpos
    -- Apply `gnp_coloringSubset_var_lower_bound` + `gnpVar_div_exp_sq_div_const`!
    have hfkg := gnp_coloringSubset_var_lower_bound (k := k n) (a := a) hp_pos.le hp1
      (boundedColorings n (k n) a) hEZ_pos hVarI_pos
    have hscale := gnpVar_div_exp_sq_div_const (n := n) p
      (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos (k n))))
      (fun G => (truncatedColoringCount G (k n) a : ℝ))
    dsimp only at hfkg ⊢
    rw [hscale]
    refine le_trans ?_ hfkg
    -- Compare `(1 - δ) * N^2 / E[I_a]` with `((1 - (1-p)^{C(a,2)}) * N)^2 / Var(I_a)`!
    have h1mp_le : (1 - p) ^ (a.choose 2) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hpow_eq : (1 - p) ^ (a.choose 2) = Real.exp (-(-Real.log (1 - p)) * ((a.choose 2 : ℕ) : ℝ)) := by
        rw [← Real.exp_log (pow_pos h1p_pos _), Real.log_pow]; congr 1; ring
      rw [hpow_eq, Real.rpow_def_of_pos hn_pos, choose_two_cast]
      refine Real.exp_le_exp.mpr ?_
      have ha2r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge2
      have h1 : (a : ℝ) - 1 ≥ (a : ℝ) / 2 := by linarith
      have h2 : (a : ℝ) * ((a : ℝ) - 1) / 2 ≥ (a : ℝ) / 2 := by nlinarith only [ha2r, h1]
      have h3 := mul_le_mul_of_nonneg_left h2 hq_pos.le
      have hlog_pos : 0 < Real.log (n : ℝ) := by
        have h1000 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        exact Real.log_pos h1000
      nlinarith only [h3, hqp_a_lo, hlog_pos]
    have h1mp_lt : (1 - p) ^ (a.choose 2) ≤ ε := by
      have h1 : (n : ℝ) ^ (-(1 : ℝ) / 2) < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hpn
        exact hpn
      linarith
    have hcoef_le : (1 - δ) / gnpExp n p (fun G => (indepSetCount G a : ℝ))
        ≤ (1 - (1 - p) ^ (a.choose 2)) ^ 2 / gnpVar n p (fun G => (indepSetCount G a : ℝ)) := by
      have h1 : (1 - δ) * (1 + ε) ≤ (1 - ε) ^ 2 := by nlinarith only [hε0, hε_le, hε_δ]
      have h2 : (1 - ε) ^ 2 ≤ (1 - (1 - p) ^ (a.choose 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h3 : (1 - δ) * gnpVar n p (fun G => (indepSetCount G a : ℝ))
          ≤ (1 - (1 - p) ^ (a.choose 2)) ^ 2 * gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
        by_cases h1d : 0 ≤ 1 - δ
        · have hmul := mul_le_mul_of_nonneg_left hVarI_hi h1d
          have hmul2 := mul_le_mul_of_nonneg_right (le_trans h1 h2) hEa_pos.le
          linarith
        · push Not at h1d
          have hL : (1 - δ) * gnpVar n p (fun G => (indepSetCount G a : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h1d.le hVarI_pos.le
          have hR : 0 ≤ (1 - (1 - p) ^ (a.choose 2)) ^ 2 * gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
            positivity
          linarith
      exact (div_le_div_iff₀ hEa_pos hVarI_pos).mpr h3
    have hN_sq_nn : 0 ≤ (expectedClassCount n (k n) a a p) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hcoef_le hN_sq_nn
    have hL : (1 - δ) / gnpExp n p (fun G => (indepSetCount G a : ℝ))
          * (expectedClassCount n (k n) a a p) ^ 2
        = (1 - δ) * (expectedClassCount n (k n) a a p) ^ 2
            / gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by ring
    have hR : (1 - (1 - p) ^ (a.choose 2)) ^ 2 / gnpVar n p (fun G => (indepSetCount G a : ℝ))
          * (expectedClassCount n (k n) a a p) ^ 2
        = ((1 - (1 - p) ^ (a.choose 2)) * expectedClassCount n (k n) a a p) ^ 2
            / gnpVar n p (fun G => (indepSetCount G a : ℝ)) := by ring
    change (1 - δ) * (expectedClassCount n (k n) a a p) ^ 2
        / gnpExp n p (fun G => (indepSetCount G a : ℝ))
      ≤ ((1 - (1 - p) ^ (a.choose 2)) * expectedClassCount n (k n) a a p) ^ 2
          / gnpVar n p (fun G => (indepSetCount G a : ℝ))
    linarith
  refine ⟨hratio_fn, ?_⟩
  intro δ hδ
  have hpow_neg : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < δ / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hratio_fn (1 / 2) (by norm_num),
    hpart3 (δ / 4) (by positivity),
    alphaPlus_spec_eventually hc0,
    (tendsto_omegaSeq_atTop hc0).eventually_gt_atTop 2,
    hpow_neg.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
    Filter.eventually_ge_atTop 2]
    with n hrat hp3 hspec hω2 hpn hn2
  dsimp only at hrat ⊢
  set p := c / Real.log (n : ℝ)
  set a := alphaPlus c n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEa_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) :=
    lt_of_lt_of_le (inv_pos.mpr (by linarith)) hspec.2.1
  have hN_sq : (n : ℝ) ^ (2 - 4 / c - δ / 2) ≤ (expectedClassCount n (k n) a a p) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hp3.1 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at h1
    have hexp : (1 - 2 / c - δ / 4) * (2 : ℕ) = 2 - 4 / c - δ / 2 := by push_cast; ring
    rwa [hexp] at h1
  have hhalf_ge : (n : ℝ) ^ (-(δ / 2)) ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hpn
    exact hpn.le
  have hnum : (n : ℝ) ^ (2 - 4 / c - δ) ≤ (1 - 1 / 2) * (expectedClassCount n (k n) a a p) ^ 2 := by
    calc (n : ℝ) ^ (2 - 4 / c - δ)
        = (n : ℝ) ^ (-(δ / 2)) * (n : ℝ) ^ (2 - 4 / c - δ / 2) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (1 - 1 / 2) * (expectedClassCount n (k n) a a p) ^ 2 :=
            mul_le_mul (by linarith) hN_sq (by positivity) (by norm_num)
  exact le_trans (div_le_div_of_nonneg_right hnum hEa_pos.le) hrat

/-- **Theorem 1.3(4) Every-`n` Polynomial Variance Explosion for `c > 4` (End-to-End):**
In `G(n, c / ln n)` for fixed `c > 4` and `k n = K_trunc_gnp c n + O(1)`,
`Var(Z_{≤ α_+}) / E[Z_{≤ α_+}]^2 ≥ n^{1 - 4/c - δ}` eventually for every `δ > 0`, and `→ ∞` as `n → ∞`. -/
theorem main_thm_1_3_part4_gt_four_gnp {c : ℝ} (hc4 : 4 < c)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      (n : ℝ) ^ (1 - 4 / c - δ) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2)
    ∧ Tendsto (fun n : ℕ =>
        let p := c / Real.log (n : ℝ)
        let Z := fun G : SimpleGraph (Fin n) =>
          (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
        gnpVar n p Z / (gnpExp n p Z) ^ 2) atTop atTop := by
  have hc2 : 2 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hpart4 := (main_thm_1_3_part4_ratio_gnp hc2 hk_near).2
  have hpow : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) =>
        (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      (n : ℝ) ^ (1 - 4 / c - δ) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2 := by
    intro δ hδ
    filter_upwards [hpart4 δ hδ, alphaPlus_exp_le_n_eventually hc0, alphaPlus_spec_eventually hc0,
      (tendsto_omegaSeq_atTop hc0).eventually_gt_atTop 2, Filter.eventually_ge_atTop 2]
      with n h4 hEa_le hspec hω2 hn2
    dsimp only at h4 ⊢
    set p := c / Real.log (n : ℝ)
    set a := alphaPlus c n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hEa_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) :=
      lt_of_lt_of_le (inv_pos.mpr (by linarith)) hspec.2.1
    have hstep : (n : ℝ) ^ (1 - 4 / c - δ)
        ≤ (n : ℝ) ^ (2 - 4 / c - δ) / gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
      calc (n : ℝ) ^ (1 - 4 / c - δ)
          = (n : ℝ) ^ (2 - 4 / c - δ) / (n : ℝ) := by
              have hsp : (1 - 4 / c - δ : ℝ) = (2 - 4 / c - δ) - 1 := by ring
              rw [hsp, Real.rpow_sub hn_pos, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (2 - 4 / c - δ) / gnpExp n p (fun G => (indepSetCount G a : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hEa_pos hEa_le
    exact le_trans hstep h4
  refine ⟨hpow, ?_⟩
  have hexp_pos : 0 < (1 - 4 / c) / 2 := by
    have h1 : 4 / c < 1 := (div_lt_one hc0).mpr hc4
    linarith
  have hlim_top : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 - 4 / c) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlim_top
  filter_upwards [hpow ((1 - 4 / c) / 2) hexp_pos] with n hn
  have heq : 1 - 4 / c - (1 - 4 / c) / 2 = (1 - 4 / c) / 2 := by ring
  simpa [heq] using hn

/-! ### Part 5: End-to-End Theorem 1.3(1) — Polynomial Failure of `K_all` in `G(n, p)` and `G(n, m)` -/

/-- Elementary `G(n, m)`-to-`G(n, p)` comparison for independent-set / coloring probabilities:
for `m = ⌊p * N⌋₊`, `0 < p ≤ 1 / 2`, `1 ≤ N`, and any `F : ℕ`:
`C(N - F, m) / C(N, m) ≤ (1 - p)^F * exp (2 * F / N)`. -/
theorem choose_sub_div_choose_le_exp_mul_pow {N : ℕ} {p : ℝ}
    (hN : 1 ≤ N) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (F : ℕ) :
    let m := ⌊p * (N : ℝ)⌋₊
    (((N - F).choose m : ℝ) / (N.choose m : ℝ))
      ≤ (1 - p) ^ F * Real.exp (2 * (F : ℝ) / (N : ℝ)) := by
  intro m
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm_le_real : (m : ℝ) ≤ p * (N : ℝ) := Nat.floor_le (by positivity)
  have hm_le_N : m ≤ N := by
    have : (m : ℝ) ≤ (N : ℝ) := by nlinarith only [hm_le_real, hp1, hN_pos]
    exact_mod_cast this
  have hbase := choose_sub_div_choose_le_pow hm_le_N hN F
  have h1m_le : 1 - (m : ℝ) / (N : ℝ) ≤ (1 - p) * Real.exp (2 / (N : ℝ)) := by
    have hlt : p * (N : ℝ) - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one (p * (N : ℝ))
      linarith
    have hdiv : p - 1 / (N : ℝ) ≤ (m : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      have hrew : (p - 1 / (N : ℝ)) * (N : ℝ) = p * (N : ℝ) - 1 := by field_simp [ne_of_gt hN_pos]
      linarith
    have h1p_ge : (1 / 2 : ℝ) ≤ 1 - p := by linarith
    have hexp : 1 + 2 / (N : ℝ) ≤ Real.exp (2 / (N : ℝ)) := by
      linarith [Real.add_one_le_exp (2 / (N : ℝ))]
    have hmul : (1 - p) * (1 + 2 / (N : ℝ)) ≤ (1 - p) * Real.exp (2 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    have hstep : 1 - p + 1 / (N : ℝ) ≤ (1 - p) * (1 + 2 / (N : ℝ)) := by
      have h1 : 1 / (N : ℝ) ≤ (1 - p) * (2 / (N : ℝ)) := by
        have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
        have hrew : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
        nlinarith only [h1p_ge, hpos, hrew]
      linarith
    linarith
  have h1m_nn : 0 ≤ 1 - (m : ℝ) / (N : ℝ) := by
    have : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hm_le_N)
    linarith
  calc
    (((N - F).choose m : ℝ) / (N.choose m : ℝ))
        ≤ (1 - (m : ℝ) / (N : ℝ)) ^ F := hbase
    _ ≤ ((1 - p) * Real.exp (2 / (N : ℝ))) ^ F := pow_le_pow_left₀ h1m_nn h1m_le F
    _ = (1 - p) ^ F * Real.exp (2 * (F : ℝ) / (N : ℝ)) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring

/-- Modular exponent-dominance helper for `gnpExp_truncated_shift_tendsto_zero`. -/
private lemma shift_exponent_dominance_helper {c δ' η σ₀ k'_r dk_r w_a1 : ℝ} {n : ℕ}
    (hc0 : 0 < c) (hδ'0 : 0 < δ') (hη_cδ : 10 * η / c ≤ δ' / 4)
    (hn1000 : 1000 ≤ n) (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hlog3_mul : (Real.log (n : ℝ)) ^ 3 ≤ c ^ 2 / ((10 : ℝ) ^ 10 * (c + 1)) * (n : ℝ) ^ (δ' / 4))
    (hσ₀_pos : 0 < σ₀) (hσ_le : σ₀ ≤ 2 * (Real.log (n : ℝ) / c))
    (hk'_ge : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ k'_r)
    (hdk_ge1 : 1 ≤ dk_r) (hdk_le : dk_r ≤ 2 * (n : ℝ) ^ (1 - 2 / c - δ'))
    (hwa1 : (1 / (12 * σ₀)) * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)) ≤ w_a1) :
    Real.log (1000 * (n : ℝ)) + dk_r * ((25 / c) * (Real.log (n : ℝ)) ^ 3) - k'_r * w_a1
      ≤ -(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 / c - δ' / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnd4_pos : 0 < (n : ℝ) ^ (δ' / 4) := Real.rpow_pos_of_pos hn_pos _
  have hkw_ge : (n : ℝ) ^ (1 - 2 / c - δ' / 2) ≤ k'_r * w_a1 := by
    have hden_le : (2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * σ₀) ≤ (n : ℝ) ^ (δ' / 4) := by
      have h1 : (2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * σ₀)
          ≤ (2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * (2 * (Real.log (n : ℝ) / c))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * (2 * (Real.log (n : ℝ) / c)))
          = (55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3 := by ring
      have h3 := mul_le_mul_of_nonneg_left hlog3_mul (by positivity : (0 : ℝ) ≤ 55.2 / c ^ 2)
      have h4 : (55.2 / c ^ 2) * (c ^ 2 / ((10 : ℝ) ^ 10 * (c + 1)) * (n : ℝ) ^ (δ' / 4))
          = (55.2 / ((10 : ℝ) ^ 10 * (c + 1))) * (n : ℝ) ^ (δ' / 4) := by
        field_simp [ne_of_gt hc0, ne_of_gt (by linarith : 0 < c + 1)]
      have h5 : 55.2 / ((10 : ℝ) ^ 10 * (c + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h6 : (55.2 / ((10 : ℝ) ^ 10 * (c + 1))) * (n : ℝ) ^ (δ' / 4) ≤ (n : ℝ) ^ (δ' / 4) := by
        have := mul_le_mul_of_nonneg_right h5 hnd4_pos.le; linarith
      linarith
    have hexp_ge : (n : ℝ) ^ (-(2 / c) - δ' / 4)
        ≤ Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hcoef : -(2 / c) - δ' / 4 ≤ -(2 / c) * (1 + 5 * η) := by
        have hrew : -(2 / c) * (1 + 5 * η) = -(2 / c) - 10 * η / c := by ring
        linarith
      have := mul_le_mul_of_nonneg_right hcoef hlog_pos.le
      linarith
    calc (n : ℝ) ^ (1 - 2 / c - δ' / 2)
        = ((n : ℝ) / (n : ℝ) ^ (δ' / 4)) * (n : ℝ) ^ (-(2 / c) - δ' / 4) := by
            have hsp : (1 - 2 / c - δ' / 2 : ℝ) = (1 - δ' / 4) + (-(2 / c) - δ' / 4) := by ring
            rw [hsp, Real.rpow_add hn_pos, Real.rpow_sub hn_pos, Real.rpow_one]
      _ ≤ ((n : ℝ) / ((2.3 / c * (Real.log (n : ℝ)) ^ 2) * (12 * σ₀)))
            * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_le) hexp_ge
              (by positivity) (by positivity)
      _ = ((n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2))
            * ((1 / (12 * σ₀)) * Real.exp (-(2 / c) * (1 + 5 * η) * Real.log (n : ℝ))) := by ring
      _ ≤ k'_r * w_a1 := mul_le_mul hk'_ge hwa1 (by positivity) (le_trans (by positivity) hk'_ge)
  have hterm2 : dk_r * ((25 / c) * (Real.log (n : ℝ)) ^ 3)
      ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 2 / c - δ' / 2) := by
    have h1 : (25 / c) * (Real.log (n : ℝ)) ^ 3 ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (δ' / 4) := by
      have hmul := mul_le_mul_of_nonneg_left hlog3_mul (by positivity : (0 : ℝ) ≤ 25 / c)
      have hcan : 25 / c * (c ^ 2 / ((10 : ℝ) ^ 10 * (c + 1)) * (n : ℝ) ^ (δ' / 4))
          = (25 * c / ((10 : ℝ) ^ 10 * (c + 1))) * (n : ℝ) ^ (δ' / 4) := by
        field_simp [ne_of_gt hc0, ne_of_gt (by linarith : 0 < c + 1)]
      have hc_le : 25 * c / ((10 : ℝ) ^ 10 * (c + 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have := mul_le_mul_of_nonneg_right hc_le hnd4_pos.le
      linarith
    have hnd_mono : (n : ℝ) ^ (δ' / 4) ≤ (n : ℝ) ^ (δ' / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    calc dk_r * ((25 / c) * (Real.log (n : ℝ)) ^ 3)
        ≤ (2 * (n : ℝ) ^ (1 - 2 / c - δ')) * ((1 / 8 : ℝ) * (n : ℝ) ^ (δ' / 2)) :=
          mul_le_mul hdk_le (by linarith) (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 2 / c - δ' / 2) := by
          have hrew : (2 * (n : ℝ) ^ (1 - 2 / c - δ')) * ((1 / 8 : ℝ) * (n : ℝ) ^ (δ' / 2))
              = (1 / 4 : ℝ) * ((n : ℝ) ^ (1 - 2 / c - δ') * (n : ℝ) ^ (δ' / 2)) := by ring
          rw [hrew, ← Real.rpow_add hn_pos]; congr 2; ring
  have hterm1 : Real.log (1000 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 2 / c - δ' / 2) := by
    have h1 : Real.log (1000 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)]
      have h1000 : Real.log 1000 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn1000)
      linarith
    have h2 : 2 * Real.log (n : ℝ) ≤ (25 / c) * (Real.log (n : ℝ)) ^ 3 := by
      have hrew : (25 / c) * (Real.log (n : ℝ)) ^ 3
          = 25 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) * Real.log (n : ℝ) := by ring
      rw [hrew]
      have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
      have hlog1 : 1 ≤ Real.log (n : ℝ) := by linarith
      have hstep1 : 2 ≤ 25 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by nlinarith only [hlc, hlog1]
      have := mul_le_mul_of_nonneg_right hstep1 hlog_pos.le
      linarith
    have h4 : (25 / c) * (Real.log (n : ℝ)) ^ 3 ≤ dk_r * ((25 / c) * (Real.log (n : ℝ)) ^ 3) := by
      have := mul_le_mul_of_nonneg_right hdk_ge1 (by positivity : (0 : ℝ) ≤ (25 / c) * (Real.log (n : ℝ)) ^ 3)
      linarith
    linarith
  linarith

/-- **Core Exponential Decay of `Z_{≤ α_+}(K_all + ⌊n^{1 - 2/c - δ'}⌋₊)` (Theorem 1.3(1)):**
For any `c > 2` and `0 < δ' ≤ (1 - 2 / c) / 4`, letting `k' n := K_all_gnp c n + ⌊n^{1 - 2/c - δ'}⌋₊`,
the `α_+`-truncated first moment `Z_trunc_gnp n (k' n) (alphaPlus c n) (c / ln n)` tends to `0`. -/
theorem gnpExp_truncated_shift_tendsto_zero {c δ' : ℝ} (hc2 : 2 < c)
    (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ (1 - 2 / c) / 4) :
    Tendsto
      (fun n : ℕ =>
        Z_trunc_gnp n (K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊) (alphaPlus c n)
          (c / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  have hc0 : 0 < c := by linarith
  set η := min (1 / 16 : ℝ) (c * δ' / 40)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 8 := le_trans (min_le_left _ _) (by norm_num)
  have hη_cδ : 10 * η / c ≤ δ' / 4 := by
    have h1 : η ≤ c * δ' / 40 := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 10 / c)
    have hcan : c * δ' / 40 * (10 / c) = δ' / 4 := by field_simp [ne_of_gt hc0]; ring
    have hrew : 10 * η / c = η * (10 / c) := by ring
    linarith
  have hk₀_near : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n
        ∧ k₀ ≤ (K_all_gnp c n - 1) + 1 ∧ (K_all_gnp c n - 1) ≤ k₀ + 1 := by
    filter_upwards [K_thresholds_asymptotics_eventually hc0] with n hK
    have hk_ge : 1 ≤ K_all_gnp c n := le_trans (by norm_num) hK.2.2.2.2.1
    exact ⟨K_all_gnp c n, le_rfl, hK.2.2.2.2.2.1, by omega, by omega⟩
  have hlog_top := tendsto_log_nat_atTop
  have hlog3_rpow := tendsto_log_pow_div_rpow_zero 3 (by positivity : (0 : ℝ) < δ' / 4)
  have hexp_main_pos : 0 < 1 - 2 / c - δ' / 2 := by
    have h1 : 2 / c < 1 := (div_lt_one hc0).mpr hc2
    linarith
  have htop_exp : Tendsto (fun n : ℕ => Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 / c - δ' / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 2 / c - δ' / 2)) atTop atTop :=
      (tendsto_rpow_atTop hexp_main_pos).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => -(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 / c - δ' / 2)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) h1
    exact Real.tendsto_exp_atBot.comp h2
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ Z_trunc_gnp n (K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊) (alphaPlus c n) (c / Real.log (n : ℝ))
      ∧ Z_trunc_gnp n (K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊) (alphaPlus c n) (c / Real.log (n : ℝ))
          ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 / c - δ' / 2)) := by
    filter_upwards [offset_k_asymptotics_eventually hc0 hk₀_near,
      K_thresholds_asymptotics_eventually hc0,
      alphaPlus_asymptotics_eventually hc0,
      Filter.eventually_ge_atTop 1000,
      hlog_top.eventually (Filter.eventually_ge_atTop
        (max (1000 * c + 1000) (max ((40 * c + 200) / η) ((120000 : ℝ) * c / η ^ 2)))),
      hlog3_rpow.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c ^ 2 / ((10 : ℝ) ^ 10 * (c + 1)))),
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 / c - δ')).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4]
      with n hk₀n hKn hasym hn1000 hlog_big hlog3_sm hnd_ge4
    rcases hk₀n with ⟨hp_pos, hp_half, hq_pos, hq_small, hk₀_big, hk₀_le_n, hs_lo, hs_hi,
      _hbal, hdiff_lo, hdiff_hi, hhigh_k₀, _⟩
    rcases hasym with ⟨_, _, ha_ge2, h2a_le_n, _, _, _, _, _⟩
    set p := c / Real.log (n : ℝ)
    set q := -Real.log (1 - p)
    set σ₀ := 1 / Real.sqrt q
    set a := alphaPlus c n
    set k₀ := K_all_gnp c n - 1
    set k' := K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊
    set s := (n : ℝ) / (k₀ : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp1 : p ≤ 1 := by linarith
    have hp_lt1 : p < 1 := by linarith
    have hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_big
    have hlog_ge2 : (40 * c + 200) / η ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_big)
    have hlog_ge3 : (120000 : ℝ) * c / η ^ 2 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_big)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le hp_lt1]
    have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
    have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
    have hq1 : q ≤ 1 / 10000 := le_trans hq_small (by norm_num)
    have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
    have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
    have hnn : 0 ≤ Z_trunc_gnp n k' a p := by
      rw [Z_trunc_gnp_eq_div_factorial]
      exact div_nonneg (gnpExp_nonneg hp_pos.le hp1 fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ⟨hnn, ?_⟩
    -- 1. Mean-match `ν₀` at `M = n`, `k₀ = K_all - 1`
    have ha_le_n : a ≤ n := by omega
    have ha1_le_n : a + 1 ≤ n := by omega
    obtain ⟨ν₀, hν₀_pos, hν₀_mean, a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi, _hZ_lo, hZ_hi,
      hwa₀_lo, hwa₀_hi, hgap_s_a₀⟩ :=
      tilted_saddle_package hc0 hlog_ge1 hp_pos hq_pos hq_small ha_le_n hs_lo hdiff_lo
    -- 2. Since `Z_all_gnp n k₀ p < 1` and `sumProb n k₀ w n ≥ 1 / (1000 * √k₀ * σ₀) ≥ 1 / (1000 * n)`:
    have hk_spec := K_all_gnp_spec (c := c) (n := n) (by omega) hp_pos.le hp1
    have hKall_ge : (10 : ℕ) ^ 96 ≤ K_all_gnp c n := hKn.2.2.2.2.1
    have hZall_lt1 : Z_all_gnp n k₀ p < 1 := hk_spec.2.2 k₀ (by omega) (by omega)
    have hshift0 : |(n : ℝ) - (k₀ : ℝ) * finMean n (tiltedPMF n ν₀ q)|
        ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt (k₀ : ℝ) * σ₀ := by
      rw [hν₀_mean]
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
      rw [mul_div_cancel₀ (n : ℝ) hk₀_pos.ne', sub_self, abs_zero]; positivity
    have hsp_lo := tiltedPMF_lclt_lower (k := k₀) (by omega) hν₀_pos hq_pos hq1
      ha₀_le hinc hdec ha₀_lo ha₀_hi hhigh_k₀ hshift0
    have hsk₀_σ_le : Real.sqrt (k₀ : ℝ) * σ₀ ≤ (n : ℝ) := by
      have h1 : Real.sqrt (k₀ : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk₀_le_n)
      have h2 : σ₀ ≤ Real.sqrt (n : ℝ) := by
        have hσ2 : σ₀ ^ 2 ≤ (n : ℝ) := by
          rw [hσ₀_sq]
          have h1q : 1 / q ≤ Real.log (n : ℝ) / c := by
            calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
              _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
          have hlc_le_s : Real.log (n : ℝ) / c ≤ s := by
            have hrew : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
                = 1.3 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
            rw [hrew] at hs_lo
            have h1' : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
            have hlc_nn : 0 ≤ Real.log (n : ℝ) / c := by positivity
            nlinarith only [hs_lo, h1', hlc_nn]
          have hs_le_n : s ≤ (n : ℝ) := by
            dsimp only [s]; exact div_le_self hn_pos.le (by exact_mod_cast (by omega : 1 ≤ k₀))
          linarith
        have hsq := Real.sqrt_le_sqrt hσ2
        rwa [Real.sqrt_sq hσ₀_pos.le] at hsq
      calc Real.sqrt (k₀ : ℝ) * σ₀ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul h1 h2 hσ₀_pos.le (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsp_lo_n : 1 / (1000 * (n : ℝ)) ≤ sumProb n k₀ (tiltedPMF n ν₀ q) n := by
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hsp_lo
      linarith
    have hpre_le : ((n.factorial : ℝ) / ((k₀.factorial : ℝ) * ν₀ ^ n)) * (tiltedZ n ν₀ q) ^ k₀
        ≤ 1000 * (n : ℝ) := by
      rw [Z_all_gnp_eq_div_factorial, gnpExp_card_coloring_eq_tilted hp_lt1 hν₀_pos] at hZall_lt1
      have hrew : (n.factorial : ℝ) / ν₀ ^ n * (tiltedZ n ν₀ q) ^ k₀ * sumProb n k₀ (tiltedPMF n ν₀ q) n
            / (k₀.factorial : ℝ)
          = (((n.factorial : ℝ) / ((k₀.factorial : ℝ) * ν₀ ^ n)) * (tiltedZ n ν₀ q) ^ k₀)
              * sumProb n k₀ (tiltedPMF n ν₀ q) n := by ring
      rw [hrew] at hZall_lt1
      have hfac_nn : 0 ≤ ((n.factorial : ℝ) / ((k₀.factorial : ℝ) * ν₀ ^ n)) * (tiltedZ n ν₀ q) ^ k₀ := by
        have := (tiltedZ_pos n hν₀_pos q).le; positivity
      have hmul := mul_le_mul_of_nonneg_left hsp_lo_n hfac_nn
      have h1 : (((n.factorial : ℝ) / ((k₀.factorial : ℝ) * ν₀ ^ n)) * (tiltedZ n ν₀ q) ^ k₀)
          * (1 / (1000 * (n : ℝ))) ≤ 1 := le_trans hmul hZall_lt1.le
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1000 * (n : ℝ))
      have hcan : 1 / (1000 * (n : ℝ)) * (1000 * (n : ℝ)) = 1 := by field_simp [ne_of_gt hn_pos]
      have hassoc :
          ((n.factorial : ℝ) / ((k₀.factorial : ℝ) * ν₀ ^ n)) * (tiltedZ n ν₀ q) ^ k₀
              * (1 / (1000 * (n : ℝ))) * (1000 * (n : ℝ))
            = ((n.factorial : ℝ) / ((k₀.factorial : ℝ) * ν₀ ^ n)) * (tiltedZ n ν₀ q) ^ k₀
              * (1 / (1000 * (n : ℝ)) * (1000 * (n : ℝ))) := by ring
      rw [hassoc, hcan, mul_one] at h2
      linarith
    -- 3. Apply `gnpExp_truncatedColoringCount_le_tilted_pow` at `k'` with the SAME `ν₀`!
    have hZ_trunc_eq :
        ∑ j ∈ Finset.range (a + 1), ν₀ ^ j / (j.factorial : ℝ) * (1 - p) ^ (j.choose 2)
          = tiltedZ a ν₀ q := by
      unfold tiltedZ tiltedWeight
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1p : (1 - p) ^ (j.choose 2) = Real.exp (-q * ((j.choose 2 : ℕ) : ℝ)) := by
        rw [← Real.exp_log (pow_pos (by linarith : 0 < 1 - p) _), Real.log_pow]; dsimp only [q]; congr 1; ring
      rw [h1p]
    have htrunc_le := gnpExp_truncatedColoringCount_le_tilted_pow (n := n) (k := k') (a := a) hp1 hν₀_pos
    rw [hZ_trunc_eq] at htrunc_le
    have hZ_tr_div : Z_trunc_gnp n k' a p
        ≤ (1000 * (n : ℝ)) * (tiltedZ n ν₀ q) ^ (k' - k₀) * (tiltedZ a ν₀ q / tiltedZ n ν₀ q) ^ k' := by
      rw [Z_trunc_gnp_eq_div_factorial]
      have hZ_pos : 0 < tiltedZ n ν₀ q := tiltedZ_pos n hν₀_pos q
      have hk₀_le_k' : k₀ ≤ k' := by omega
      have hfac_le : (k₀.factorial : ℝ) ≤ (k'.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hk₀_le_k'
      have hfac_pos0 : (0 : ℝ) < (k₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hfac_pos' : (0 : ℝ) < (k'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hdiv_le : (n.factorial : ℝ) / ν₀ ^ n * (tiltedZ a ν₀ q) ^ k' / (k'.factorial : ℝ)
          ≤ (n.factorial : ℝ) / ν₀ ^ n * (tiltedZ a ν₀ q) ^ k' / (k₀.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by have := (tiltedZ_pos a hν₀_pos q).le; positivity) hfac_pos0 hfac_le
      have hsplit : (n.factorial : ℝ) / ν₀ ^ n * (tiltedZ a ν₀ q) ^ k' / (k₀.factorial : ℝ)
          = (((n.factorial : ℝ) / ((k₀.factorial : ℝ) * ν₀ ^ n)) * (tiltedZ n ν₀ q) ^ k₀)
              * (tiltedZ n ν₀ q) ^ (k' - k₀) * (tiltedZ a ν₀ q / tiltedZ n ν₀ q) ^ k' := by
        rw [div_pow, mul_assoc (((n.factorial : ℝ) / ((k₀.factorial : ℝ) * ν₀ ^ n))),
          ← pow_add, Nat.add_sub_of_le hk₀_le_k']
        field_simp [ne_of_gt hfac_pos0, ne_of_gt (pow_pos hν₀_pos n), ne_of_gt (pow_pos hZ_pos k')]
      have hstep := div_le_div_of_nonneg_right htrunc_le hfac_pos'.le
      refine le_trans hstep (le_trans hdiv_le ?_)
      rw [hsplit]
      have hZ_tr_nn : 0 ≤ (tiltedZ n ν₀ q) ^ (k' - k₀) * (tiltedZ a ν₀ q / tiltedZ n ν₀ q) ^ k' := by
        have := (tiltedZ_pos a hν₀_pos q).le; positivity
      have := mul_le_mul_of_nonneg_right hpre_le hZ_tr_nn
      linarith
    -- 4. Upper bound `tiltedZ n ν₀ q ≤ exp ((25 / c) * (log n)^3)` via helper:
    have hZ_ub : tiltedZ n ν₀ q ≤ Real.exp ((25 / c) * (Real.log (n : ℝ)) ^ 3) :=
      tiltedZ_exp_cube_bound hc0 hlog_ge1 hp_pos hp_half hq_pos hν₀_pos (by omega) hdec hs_hi hZ_hi hgap_s_a₀
    -- 5. Lower bound `tiltedPMF n ν₀ q (a + 1)` via helper:
    have hwa1 := (tiltedPMF_alphaPlus_offset_sandwich (add1 := 1) hc0 hη0 hη1 le_rfl
      hlog_ge1 hlog_ge2 hlog_ge3 hp_pos hp_half hq_pos hν₀_pos ha₀_le ha1_le_n
      hinc hdec ha₀_lo ha₀_hi hs_lo hdiff_lo hdiff_hi hwa₀_lo hwa₀_hi hgap_s_a₀).1
    have hZ_rat_le : tiltedZ a ν₀ q / tiltedZ n ν₀ q ≤ Real.exp (-tiltedPMF n ν₀ q (a + 1)) := by
      have hZ_pos : 0 < tiltedZ n ν₀ q := tiltedZ_pos n hν₀_pos q
      have hsplit : tiltedZ a ν₀ q + tiltedWeight ν₀ q (a + 1) ≤ tiltedZ n ν₀ q := by
        unfold tiltedZ
        rw [← Finset.sum_range_succ]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun j _ _ => (tiltedWeight_pos hν₀_pos q j).le
      have h1 : tiltedZ a ν₀ q / tiltedZ n ν₀ q ≤ 1 - tiltedPMF n ν₀ q (a + 1) := by
        simp only [tiltedPMF, ha1_le_n, ↓reduceIte]
        rw [le_sub_iff_add_le, ← add_div, div_le_one hZ_pos]
        exact hsplit
      have h2 : 1 - tiltedPMF n ν₀ q (a + 1) ≤ Real.exp (-tiltedPMF n ν₀ q (a + 1)) := by
        linarith [Real.add_one_le_exp (-tiltedPMF n ν₀ q (a + 1))]
      linarith
    -- 6. Combine exponents: `log(1000 n) + (k' - k₀) * (25/c)*(log n)^3 - k' * w(a+1) ≤ -(1/2) * n^{1 - 2/c - δ'/2}`!
    have hZ_rat_pow : (tiltedZ a ν₀ q / tiltedZ n ν₀ q) ^ k'
        ≤ Real.exp (-(k' : ℝ) * tiltedPMF n ν₀ q (a + 1)) := by
      have hnn_rat : 0 ≤ tiltedZ a ν₀ q / tiltedZ n ν₀ q :=
        div_nonneg (tiltedZ_pos a hν₀_pos q).le (tiltedZ_pos n hν₀_pos q).le
      calc (tiltedZ a ν₀ q / tiltedZ n ν₀ q) ^ k'
          ≤ (Real.exp (-tiltedPMF n ν₀ q (a + 1))) ^ k' := pow_le_pow_left₀ hnn_rat hZ_rat_le k'
        _ = Real.exp (-(k' : ℝ) * tiltedPMF n ν₀ q (a + 1)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hZ_diff_pow : (tiltedZ n ν₀ q) ^ (k' - k₀)
        ≤ Real.exp (((k' - k₀ : ℕ) : ℝ) * ((25 / c) * (Real.log (n : ℝ)) ^ 3)) := by
      calc (tiltedZ n ν₀ q) ^ (k' - k₀)
          ≤ (Real.exp ((25 / c) * (Real.log (n : ℝ)) ^ 3)) ^ (k' - k₀) :=
            pow_le_pow_left₀ (tiltedZ_pos n hν₀_pos q).le hZ_ub (k' - k₀)
        _ = Real.exp (((k' - k₀ : ℕ) : ℝ) * ((25 / c) * (Real.log (n : ℝ)) ^ 3)) := by
            rw [← Real.exp_natCast_mul]
    have h1000n : 1000 * (n : ℝ) = Real.exp (Real.log (1000 * (n : ℝ))) :=
      (Real.exp_log (by positivity)).symm
    have htotal_le : Z_trunc_gnp n k' a p
        ≤ Real.exp (Real.log (1000 * (n : ℝ))
            + ((k' - k₀ : ℕ) : ℝ) * ((25 / c) * (Real.log (n : ℝ)) ^ 3)
            - (k' : ℝ) * tiltedPMF n ν₀ q (a + 1)) := by
      calc Z_trunc_gnp n k' a p
          ≤ (1000 * (n : ℝ)) * (tiltedZ n ν₀ q) ^ (k' - k₀) * (tiltedZ a ν₀ q / tiltedZ n ν₀ q) ^ k' := hZ_tr_div
        _ ≤ Real.exp (Real.log (1000 * (n : ℝ)))
              * Real.exp (((k' - k₀ : ℕ) : ℝ) * ((25 / c) * (Real.log (n : ℝ)) ^ 3))
              * Real.exp (-(k' : ℝ) * tiltedPMF n ν₀ q (a + 1)) := by
            rw [← h1000n]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hZ_diff_pow (by positivity)) hZ_rat_pow
              (pow_nonneg (div_nonneg (tiltedZ_pos a hν₀_pos q).le (tiltedZ_pos n hν₀_pos q).le) k')
              (by positivity)
        _ = Real.exp (Real.log (1000 * (n : ℝ))
              + ((k' - k₀ : ℕ) : ℝ) * ((25 / c) * (Real.log (n : ℝ)) ^ 3)
              - (k' : ℝ) * tiltedPMF n ν₀ q (a + 1)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine le_trans htotal_le (Real.exp_le_exp.mpr ?_)
    -- Show `log(1000 n) + (k'-k₀)*(25/c)*(log n)^3 - k'*w(a+1) ≤ -(1/2) * n^{1 - 2/c - δ'/2}` via helper!
    have hlog3_lt : (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (δ' / 4) < c ^ 2 / ((10 : ℝ) ^ 10 * (c + 1)) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlog3_sm
      exact hlog3_sm
    have hnd4_pos : 0 < (n : ℝ) ^ (δ' / 4) := Real.rpow_pos_of_pos hn_pos _
    have hlog3_mul : (Real.log (n : ℝ)) ^ 3 ≤ c ^ 2 / ((10 : ℝ) ^ 10 * (c + 1)) * (n : ℝ) ^ (δ' / 4) :=
      (div_le_iff₀ hnd4_pos).mp hlog3_lt.le
    have hk'_ge : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k' : ℝ) := by
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
      have hk₀_ge : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k₀ : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hcan : s * (k₀ : ℝ) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hk₀_pos.ne'
        have := mul_le_mul_of_nonneg_right hs_hi hk₀_pos.le
        linarith
      have hle : (k₀ : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (by omega : k₀ ≤ k')
      linarith
    have hσ_le : σ₀ ≤ 2 * (Real.log (n : ℝ) / c) := by
      have h1 : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
        rw [hσ₀_sq]
        calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
          _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      have h2 : σ₀ ≤ σ₀ ^ 2 + 1 := by nlinarith only [sq_nonneg (σ₀ - 1)]
      have h3 : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
      linarith
    have hkk : ((k' - k₀ : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 2 / c - δ') := by
      have hsub : k' - k₀ = 1 + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊ := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]
      have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 - 2 / c - δ'))
      dsimp only [Function.comp_apply] at hnd_ge4
      linarith
    have hdk_ge1 : (1 : ℝ) ≤ ((k' - k₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k' - k₀)
    exact shift_exponent_dominance_helper hc0 hδ'0 hη_cδ hn1000 hlog_ge1 hlog3_mul
      hσ₀_pos hσ_le hk'_ge hdk_ge1 hkk hwa1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_exp
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- **Theorem 1.3(1) in `G(n, p)` (End-to-End over Native Mathlib `SimpleGraph.chromaticNumber`):**
For any fixed `c > 2` and `δ > 0`, whp in `G(n, c / ln n)`:
`χ(G) > K_all_gnp c n + ⌊n^{1 - 2/c - δ}⌋₊`. -/
theorem main_thm_1_3_part1_gnp {c δ : ℝ} (hc2 : 2 < c) (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ =>
        gnpProb n (c / Real.log (n : ℝ))
          (fun G => ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞) < G.chromaticNumber))
      atTop (𝓝 1) := by
  have hc0 : 0 < c := by linarith
  set δ' := min δ ((1 - 2 / c) / 4)
  have hδ'0 : 0 < δ' := lt_min hδ (by
    have : 2 / c < 1 := (div_lt_one hc0).mpr hc2; linarith)
  have hδ'1 : δ' ≤ (1 - 2 / c) / 4 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have htr_lim := gnpExp_truncated_shift_tendsto_zero hc2 hδ'0 hδ'1
  have hind_lim := tendsto_gnpExp_indepSetCount_alphaPlus_succ hc0
  have hsum_lim : Tendsto
      (fun n : ℕ =>
        (n.choose (alphaPlus c n + 1) : ℝ) * (1 - c / Real.log (n : ℝ)) ^ ((alphaPlus c n + 1).choose 2)
          + Z_trunc_gnp n (K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊) (alphaPlus c n)
              (c / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    simp_rw [← gnpExp_indepSetCount]
    simpa using hind_lim.add htr_lim
  have hle_zero : Tendsto
      (fun n : ℕ =>
        gnpProb n (c / Real.log (n : ℝ))
          (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞)))
      atTop (𝓝 0) := by
    have hnn : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ gnpProb n (c / Real.log (n : ℝ))
          (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞)) := by
      filter_upwards [K_thresholds_asymptotics_eventually hc0] with n hK
      exact gnpProb_nonneg hK.1.le (le_trans hK.2.1 (by norm_num)) _
    have hub : ∀ᶠ n : ℕ in Filter.atTop,
        gnpProb n (c / Real.log (n : ℝ))
            (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞))
          ≤ (n.choose (alphaPlus c n + 1) : ℝ) * (1 - c / Real.log (n : ℝ)) ^ ((alphaPlus c n + 1).choose 2)
              + Z_trunc_gnp n (K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊) (alphaPlus c n)
                  (c / Real.log (n : ℝ)) := by
      have hlog_top := tendsto_log_nat_atTop
      have hnd_small := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 / c + δ')).comp tendsto_natCast_atTop_atTop
      filter_upwards [K_thresholds_asymptotics_eventually hc0,
        alphaPlus_asymptotics_eventually hc0,
        Filter.eventually_ge_atTop 1000,
        hlog_top.eventually (Filter.eventually_ge_atTop (1000 * c + 1000)),
        hnd_small.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))]
        with n hK hasym hn1000 hlog_ge hnd_sm
      rcases hK with ⟨hp_pos, hp_half, _, _, hk₁_big, hk₁_le_k₂, _, _, hdiff_fn⟩
      rcases hasym with ⟨_, _, ha_ge2, _, _, _, _, _, _⟩
      set p := c / Real.log (n : ℝ)
      have hp1 : p ≤ 1 := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmono_k : K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊
          ≤ K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊ := by
        refine Nat.add_le_add_left (Nat.floor_mono ?_) _
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have hk'_le_n : K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊ ≤ n := by
        have hK_le : (K_all_gnp c n : ℝ) ≤ (n : ℝ) / 2 := by
          have hs_lo := (hdiff_fn (K_all_gnp c n) le_rfl hk₁_le_k₂).1
          have hs_ge2 : 2 ≤ (n : ℝ) / (K_all_gnp c n : ℝ) := by
            have h1 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
            have hrew : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.4 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
            rw [hrew] at hs_lo; nlinarith only [hs_lo, h1, hlog_ge, hc0]
          have hk_pos : (0 : ℝ) < (K_all_gnp c n : ℝ) := by exact_mod_cast (by omega : 0 < K_all_gnp c n)
          have hcan : (n : ℝ) / (K_all_gnp c n : ℝ) * (K_all_gnp c n : ℝ) = (n : ℝ) :=
            div_mul_cancel₀ (n : ℝ) hk_pos.ne'
          nlinarith only [hs_ge2, hcan, hk_pos]
        have hfl_le : (⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊ : ℝ) ≤ (n : ℝ) / 4 := by
          have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 - 2 / c - δ'))
          have h2 : (n : ℝ) ^ (-(2 / c + δ')) < 1 / 4 := by
            dsimp only [Function.comp_apply] at hnd_sm
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hnd_sm
            exact hnd_sm
          have h3 : (n : ℝ) ^ (1 - 2 / c - δ') = (n : ℝ) * (n : ℝ) ^ (-(2 / c + δ')) := by
            have hsp : (1 - 2 / c - δ' : ℝ) = 1 + -(2 / c + δ') := by ring
            rw [hsp, Real.rpow_add hn_pos, Real.rpow_one]
          nlinarith only [h1, h2, h3, hn_pos]
        have hsum_r : ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast; linarith
        exact_mod_cast hsum_r
      calc
        gnpProb n p (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞))
            ≤ gnpProb n p (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊ : ℕ) : ℕ∞)) :=
              gnpProb_mono hp_pos.le hp1 fun G hchi => le_trans hchi (by exact_mod_cast hmono_k)
        _ ≤ (n.choose (alphaPlus c n + 1) : ℝ) * (1 - p) ^ ((alphaPlus c n + 1).choose 2)
              + Z_trunc_gnp n (K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊) (alphaPlus c n) p :=
              gnpProb_chromaticNumber_le_bounded_classes hp_pos.le hp1 hk'_le_n (by omega)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim hnn hub
  have hcompl : ∀ n : ℕ,
      gnpProb n (c / Real.log (n : ℝ))
          (fun G => ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞) < G.chromaticNumber)
        = 1 - gnpProb n (c / Real.log (n : ℝ))
            (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞)) := by
    intro n
    have hnot : (fun G : SimpleGraph (Fin n) =>
        ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞) < G.chromaticNumber)
        = (fun G => ¬ (G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞))) := by
      funext G; exact propext not_le.symm
    rw [hnot, gnpProb_compl]
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub hle_zero

/-- **Theorem 1.3(1) in `G(n, m)` (End-to-End over Native Mathlib `SimpleGraph.chromaticNumber`):**
For any fixed `c > 2` and `δ > 0`, letting `m n := ⌊(c / ln n) * C(n, 2)⌋₊`, whp in `G(n, m n)`:
`χ(G) > K_all_gnp c n + ⌊n^{1 - 2/c - δ}⌋₊`. -/
theorem main_thm_1_3_part1_gnm {c δ : ℝ} (hc2 : 2 < c) (hδ : 0 < δ) :
    Tendsto
      (fun n : ℕ =>
        gnmProb n ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
          (fun G => ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞) < G.chromaticNumber))
      atTop (𝓝 1) := by
  have hc0 : 0 < c := by linarith
  set δ' := min δ ((1 - 2 / c) / 4)
  have hδ'0 : 0 < δ' := lt_min hδ (by
    have : 2 / c < 1 := (div_lt_one hc0).mpr hc2; linarith)
  have hδ'1 : δ' ≤ (1 - 2 / c) / 4 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have htr_lim := gnpExp_truncated_shift_tendsto_zero hc2 hδ'0 hδ'1
  have hind_lim := tendsto_gnpExp_indepSetCount_alphaPlus_succ hc0
  have hsum_lim : Tendsto
      (fun n : ℕ =>
        2 * (gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n + 1) : ℝ))
          + Z_trunc_gnp n (K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊) (alphaPlus c n)
              (c / Real.log (n : ℝ))))
      atTop (𝓝 0) := by
    simpa using (hind_lim.add htr_lim).const_mul 2
  have hle_zero : Tendsto
      (fun n : ℕ =>
        gnmProb n ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
          (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞)))
      atTop (𝓝 0) := by
    have hnn : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ gnmProb n ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
          (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞)) :=
      Filter.Eventually.of_forall fun n => gnmProb_nonneg n _ _
    have hub : ∀ᶠ n : ℕ in Filter.atTop,
        gnmProb n ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
            (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞))
          ≤ 2 * (gnpExp n (c / Real.log (n : ℝ)) (fun G => (indepSetCount G (alphaPlus c n + 1) : ℝ))
              + Z_trunc_gnp n (K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊) (alphaPlus c n)
                  (c / Real.log (n : ℝ))) := by
      have hlog_top := tendsto_log_nat_atTop
      have hnd_small := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 / c + δ')).comp tendsto_natCast_atTop_atTop
      have hlog2_n := tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1)
      filter_upwards [K_thresholds_asymptotics_eventually hc0,
        alphaPlus_asymptotics_eventually hc0,
        Filter.eventually_ge_atTop 1000,
        hlog_top.eventually (Filter.eventually_ge_atTop (1000 * c + 1000)),
        hnd_small.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)),
        hlog2_n.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < c / 1000))]
        with n hK hasym hn1000 hlog_ge hnd_sm hlog2_sm
      rcases hK with ⟨hp_pos, hp_half, _, _, hk₁_big, hk₁_le_k₂, _, _, hdiff_fn⟩
      rcases hasym with ⟨_, _, ha_ge2, _, _, _, _, ha_hi, _⟩
      set p := c / Real.log (n : ℝ)
      set a := alphaPlus c n
      set m := ⌊p * ((n.choose 2 : ℕ) : ℝ)⌋₊
      set k' := K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN1 : 1 ≤ n.choose 2 := by
        have := Nat.choose_le_choose 2 (by omega : 2 ≤ n); norm_num at this; omega
      have hmono_k : K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ ≤ k' := by
        refine Nat.add_le_add_left (Nat.floor_mono ?_) _
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have hk'_le_n : k' ≤ n := by
        have hK_le : (K_all_gnp c n : ℝ) ≤ (n : ℝ) / 2 := by
          have hs_lo := (hdiff_fn (K_all_gnp c n) le_rfl hk₁_le_k₂).1
          have hs_ge2 : 2 ≤ (n : ℝ) / (K_all_gnp c n : ℝ) := by
            have h1 : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
            have hrew : (1.4 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.4 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
            rw [hrew] at hs_lo; nlinarith only [hs_lo, h1, hlog_ge, hc0]
          have hk_pos : (0 : ℝ) < (K_all_gnp c n : ℝ) := by exact_mod_cast (by omega : 0 < K_all_gnp c n)
          have hcan : (n : ℝ) / (K_all_gnp c n : ℝ) * (K_all_gnp c n : ℝ) = (n : ℝ) :=
            div_mul_cancel₀ (n : ℝ) hk_pos.ne'
          nlinarith only [hs_ge2, hcan, hk_pos]
        have hfl_le : (⌊(n : ℝ) ^ (1 - 2 / c - δ')⌋₊ : ℝ) ≤ (n : ℝ) / 4 := by
          have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 - 2 / c - δ'))
          have h2 : (n : ℝ) ^ (-(2 / c + δ')) < 1 / 4 := by
            dsimp only [Function.comp_apply] at hnd_sm
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hnd_sm
            exact hnd_sm
          have h3 : (n : ℝ) ^ (1 - 2 / c - δ') = (n : ℝ) * (n : ℝ) ^ (-(2 / c + δ')) := by
            have hsp : (1 - 2 / c - δ' : ℝ) = 1 + -(2 / c + δ') := by ring
            rw [hsp, Real.rpow_add hn_pos, Real.rpow_one]
          nlinarith only [h1, h2, h3, hn_pos]
        have hsum_r : ((k' : ℕ) : ℝ) ≤ (n : ℝ) := by dsimp only [k']; push_cast; linarith
        exact_mod_cast hsum_r
      -- Show `2 * F / C(n, 2) ≤ 1 / 2` (so `exp (2 * F / N) ≤ 2`) for any `F ≤ n * (a + 1)`:
      have ha_small : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 100 := by
        have h1 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) < c / 1000 := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.rpow_one] at hlog2_sm
          exact hlog2_sm
        have h2 : (Real.log (n : ℝ)) ^ 2 ≤ (c / 1000) * (n : ℝ) := (div_le_iff₀ hn_pos).mp h1.le
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2.2 / c)
        have hcan : (2.2 / c) * ((c / 1000) * (n : ℝ)) = 0.0022 * (n : ℝ) := by
          field_simp [ne_of_gt hc0]; ring
        have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
        push_cast; linarith
      have hexp_le2 : ∀ F : ℕ, (F : ℝ) ≤ (n : ℝ) * ((a + 1 : ℕ) : ℝ) →
          Real.exp (2 * (F : ℝ) / ((n.choose 2 : ℕ) : ℝ)) ≤ 2 := by
        intro F hF
        have hN_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by
          rw [choose_two_cast]
          have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
          nlinarith only [h1000]
        have hfrac : 2 * (F : ℝ) / ((n.choose 2 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left ha_small hn_pos.le
          have hrew : (n : ℝ) * ((n : ℝ) / 100) = (n : ℝ) ^ 2 / 100 := by ring
          linarith
        have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
          have hlt : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by rw [hsq]; linarith [Real.exp_one_lt_d9]
          nlinarith only [hlt, Real.exp_pos (1 / 2 : ℝ)]
        exact le_trans (Real.exp_le_exp.mpr hfrac) he2
      have hind_comp : gnmExp n m (fun G => (indepSetCount G (a + 1) : ℝ))
          ≤ 2 * gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) := by
        rw [gnmExp_indepSetCount, gnpExp_indepSetCount]
        have hch := choose_sub_div_choose_le_exp_mul_pow hN1 hp_pos.le hp_half ((a + 1).choose 2)
        have hF_le : (((a + 1).choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * ((a + 1 : ℕ) : ℝ) := by
          rw [choose_two_cast]
          have ha1_le_n : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
          have h1 := mul_le_mul_of_nonneg_right ha1_le_n (by positivity : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ))
          have ha1_nn : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := Nat.cast_nonneg (a + 1)
          nlinarith only [h1, ha1_nn]
        have he2 := hexp_le2 ((a + 1).choose 2) hF_le
        have hstep : (((n.choose 2 - (a + 1).choose 2).choose m : ℝ) / ((n.choose 2).choose m : ℝ))
            ≤ 2 * (1 - p) ^ ((a + 1).choose 2) := by
          have hmul := mul_le_mul_of_nonneg_left he2 (pow_nonneg (by linarith : 0 ≤ 1 - p) ((a + 1).choose 2))
          linarith
        have hhmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (n.choose (a + 1)))
        rw [mul_div_assoc]; linarith
      have htr_comp : gnmExp n m (fun G => (truncatedColoringCount G k' a : ℝ) / (k'.factorial : ℝ))
          ≤ 2 * Z_trunc_gnp n k' a p := by
        have hdiv_gnm : gnmExp n m (fun G => (truncatedColoringCount G k' a : ℝ) / (k'.factorial : ℝ))
            = gnmExp n m (fun G => (truncatedColoringCount G k' a : ℝ)) / (k'.factorial : ℝ) := by
          unfold gnmExp; rw [← Finset.sum_div, div_right_comm]
        rw [hdiv_gnm, Z_trunc_gnp_eq_div_factorial, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        unfold truncatedColoringCount
        rw [gnmExp_coloringSubsetCount, gnpExp_coloringSubsetCount, Finset.mul_sum]
        refine Finset.sum_le_sum fun σ hσ => ?_
        have hbdd := (Finset.mem_filter.mp hσ).2
        set F := ∑ c : Fin k', (colorClassFinset σ c).card.choose 2
        have hF_le : (F : ℝ) ≤ (n : ℝ) * ((a + 1 : ℕ) : ℝ) := by
          dsimp only [F]; rw [Nat.cast_sum]
          have hpt : ∀ c : Fin k', (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
              ≤ ((colorClassFinset σ c).card : ℝ) * ((a + 1 : ℕ) : ℝ) := fun c => by
            rw [choose_two_cast]
            have hca : ((colorClassFinset σ c).card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hbdd c
            have hnn : 0 ≤ ((colorClassFinset σ c).card : ℝ) := Nat.cast_nonneg _
            push_cast; nlinarith only [hca, hnn]
          calc ∑ c : Fin k', (((colorClassFinset σ c).card.choose 2 : ℕ) : ℝ)
              ≤ ∑ c : Fin k', ((colorClassFinset σ c).card : ℝ) * ((a + 1 : ℕ) : ℝ) :=
                Finset.sum_le_sum fun c _ => hpt c
            _ = (∑ c : Fin k', ((colorClassFinset σ c).card : ℝ)) * ((a + 1 : ℕ) : ℝ) :=
                (Finset.sum_mul _ _ _).symm
            _ = (n : ℝ) * ((a + 1 : ℕ) : ℝ) := by
                have hsum : ∑ c : Fin k', ((colorClassFinset σ c).card : ℝ) = (n : ℝ) := by
                  exact_mod_cast sum_card_colorClassFinset σ
                rw [hsum]
        have hch := choose_sub_div_choose_le_exp_mul_pow hN1 hp_pos.le hp_half F
        have he2 := hexp_le2 F hF_le
        have hmul := mul_le_mul_of_nonneg_left he2 (pow_nonneg (by linarith : 0 ≤ 1 - p) F)
        linarith
      calc
        gnmProb n m (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞))
            ≤ gnmProb n m (fun G => G.chromaticNumber ≤ (k' : ℕ∞)) :=
              gnmProb_mono n m fun G hchi => le_trans hchi (by exact_mod_cast hmono_k)
        _ ≤ gnmExp n m (fun G => (indepSetCount G (a + 1) : ℝ))
              + gnmExp n m (fun G => (truncatedColoringCount G k' a : ℝ) / (k'.factorial : ℝ)) :=
              gnmProb_chromaticNumber_le_bounded_classes hk'_le_n (by omega)
        _ ≤ 2 * (gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) + Z_trunc_gnp n k' a p) := by
              linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim hnn hub
  have hcompl : ∀ᶠ n : ℕ in Filter.atTop,
      gnmProb n ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
          (fun G => ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞) < G.chromaticNumber)
        = 1 - gnmProb n ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
            (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞)) := by
    filter_upwards [K_thresholds_asymptotics_eventually hc0, Filter.eventually_ge_atTop 2] with n hK hn2
    have hm_le : ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊ ≤ n.choose 2 := by
      have h1 : (⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊ : ℝ)
          ≤ (c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ) := Nat.floor_le (by have := hK.1; positivity)
      have h2 : (c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right (le_trans hK.2.1 (by norm_num : (1 / 2 : ℝ) ≤ 1))
          (Nat.cast_nonneg (n.choose 2))
        linarith
      exact_mod_cast le_trans h1 h2
    have hnot : (fun G : SimpleGraph (Fin n) =>
        ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞) < G.chromaticNumber)
        = (fun G => ¬ (G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞))) := by
      funext G; exact propext not_le.symm
    rw [hnot, gnmProb_compl hm_le]
  have hlim1 : Tendsto (fun n : ℕ =>
      1 - gnmProb n ⌊(c / Real.log (n : ℝ)) * ((n.choose 2 : ℕ) : ℝ)⌋₊
          (fun G => G.chromaticNumber ≤ ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞)))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hle_zero
  exact hlim1.congr' (hcompl.mono fun _ h => h.symm)

/-! ### Part 6: End-to-End Theorem 1.3(2) — Universal Second-Moment Explosion in `G(n, p)` -/

/-- Sub-helper for `exists_lottery_class_size`: proves the lower bound on `uStar = u_hi - 1`
and step-ratio upper bound `k * w aStar ≤ B * exp (2 * √(2 * c) + 2)`. -/
private lemma lottery_uStar_lower_and_step {c B η : ℝ} {n k a₀ u_hi : ℕ} {ν : ℝ}
    (hc0 : 0 < c) (_hB1 : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hlog_c : (200 * c + 400) / η ≤ Real.log (n : ℝ))
    (hlog_sq : 100 * Real.log ((56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10) ≤ η * Real.log (n : ℝ))
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hq_pos : 0 < -Real.log (1 - c / Real.log (n : ℝ)))
    (hk_lo : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k : ℝ))
    (hν : 0 < ν) (ha₀_pos : 1 ≤ a₀) (ha₀_le : a₀ ≤ n)
    (ha₀_ge_log : (1 / c) * (Real.log (n : ℝ)) ^ 2 ≤ (a₀ : ℝ))
    (hu_hi_pos : 1 ≤ u_hi) (ha₀_uhi_le : a₀ + u_hi ≤ n)
    (hmode_l : tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (a₀ - 1)
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀)
    (hwa₀_lo : 1 / (12 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
      ≤ tiltedPMF n ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀)
    (hu_hi_lt : (k : ℝ) * tiltedPMF n ν (-Real.log (1 - c / Real.log (n : ℝ))) (a₀ + u_hi) < B)
    (huStar_ub : ((u_hi - 1 : ℕ) : ℝ) ≤ (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ)) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    (1 - η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ ((u_hi - 1 : ℕ) : ℝ)
      ∧ (k : ℝ) * tiltedPMF n ν q (a₀ + (u_hi - 1)) ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2) := by
  intro q
  set p := c / Real.log (n : ℝ)
  set σ₀ := 1 / Real.sqrt q
  set w := tiltedPMF n ν q
  set uStar := u_hi - 1
  set aStar := a₀ + uStar
  have hB_pos : 0 < B := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  have hσ_le : σ₀ ≤ 2 * (Real.log (n : ℝ) / c) := by
    have h1 : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
      rw [hσ₀_sq]
      calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
        _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
    have h2 : σ₀ ≤ σ₀ ^ 2 + 1 := by nlinarith only [sq_nonneg (σ₀ - 1)]
    have h3 : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
    linarith
  have hZ_pos : 0 < tiltedZ n ν q := tiltedZ_pos n hν q
  have haStar_le_n : aStar ≤ n := by omega
  have haStar_succ_eq : aStar + 1 = a₀ + u_hi := by omega
  have h1_le_005 : (1 : ℝ) ≤ 0.05 * (Real.sqrt (2 / c) * Real.log (n : ℝ)) := by
    have hsq : (200 : ℝ) ^ 2 ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
      have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
      have hrew : (2 / c) * (Real.log (n : ℝ)) ^ 2 = 2 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
      rw [hrew]; nlinarith only [hlc, hlog_ge1, hc0]
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hlog_pos.le] at hsr
    linarith
  constructor
  · have hge := tiltedWeight_add_ge hν ha₀_pos hmode_l u_hi
    have hrat : w (a₀ + u_hi) = w a₀ * (tiltedWeight ν q (a₀ + u_hi) / tiltedWeight ν q a₀) := by
      simp only [w, tiltedPMF, ha₀_uhi_le, ha₀_le, ↓reduceIte]
      field_simp [ne_of_gt hZ_pos, ne_of_gt (tiltedWeight_pos hν q a₀)]
    have hdiv : Real.exp (-(q + 1 / (a₀ : ℝ)) * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)
        ≤ tiltedWeight ν q (a₀ + u_hi) / tiltedWeight ν q a₀ :=
      (le_div_iff₀ (tiltedWeight_pos hν q a₀)).mpr (by linarith)
    have hwa_ge : (1 / (12 * σ₀)) * Real.exp (-(q + 1 / (a₀ : ℝ)) * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)
        ≤ w (a₀ + u_hi) := by
      rw [hrat]; exact mul_le_mul hwa₀_lo hdiv (Real.exp_pos _).le (tiltedPMF_nonneg n hν q a₀)
    have hden_ge : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) ≤ (k : ℝ) * (1 / (12 * σ₀)) := by
      have hden : 12 * σ₀ ≤ 24 * (Real.log (n : ℝ) / c) := by linarith
      have hinv : 1 / (24 * (Real.log (n : ℝ) / c)) ≤ 1 / (12 * σ₀) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hmul := mul_le_mul hk_lo hinv (by positivity) (by positivity)
      have hcan : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) * (1 / (24 * (Real.log (n : ℝ) / c)))
          = (n : ℝ) / ((55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) := by
        field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]; ring
      have hle : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
          ≤ (n : ℝ) / ((55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hc0.le 2)) (by positivity))
      linarith
    have hprod_lt : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
        * Real.exp (-(q + 1 / (a₀ : ℝ)) * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2) < B := by
      have h1 : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
          * Real.exp (-(q + 1 / (a₀ : ℝ)) * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)
          ≤ (k : ℝ) * w (a₀ + u_hi) := by
        have h2 := mul_le_mul_of_nonneg_left hwa_ge (Nat.cast_nonneg k)
        have h3 := mul_le_mul_of_nonneg_right hden_ge
          (Real.exp_pos (-(q + 1 / (a₀ : ℝ)) * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2)).le
        linarith
      exact lt_of_le_of_lt h1 hu_hi_lt
    have hlog := Real.log_lt_log (by positivity) hprod_lt
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (ne_of_gt hn_pos) (by positivity), Real.log_exp] at hlog
    have hlog_lhs : (1 - η / 20) * Real.log (n : ℝ)
        ≤ (q + 1 / (a₀ : ℝ)) * (u_hi : ℝ) * ((u_hi : ℝ) + 1) / 2 := by
      have hcomb : Real.log B + Real.log ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
          ≤ Real.log ((56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith)
      have hηlog_nn : 0 ≤ η * Real.log (n : ℝ) := by positivity
      linarith
    have hq_plus_le : q + 1 / (a₀ : ℝ) ≤ (c / Real.log (n : ℝ)) * (1 + η / 20) := by
      have h1a : 1 / (a₀ : ℝ) ≤ c / (Real.log (n : ℝ)) ^ 2 := by
        calc 1 / (a₀ : ℝ) ≤ 1 / ((1 / c) * (Real.log (n : ℝ)) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) ha₀_ge_log
          _ = c / (Real.log (n : ℝ)) ^ 2 := by field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      have hp_eta : p ≤ η / 40 := by
        dsimp only [p]; rw [div_le_iff₀ hlog_pos]
        have h := (div_le_iff₀ hη0).mp hlog_c; linarith
      have hinvlog : 1 / Real.log (n : ℝ) ≤ η / 40 := by
        rw [div_le_iff₀ hlog_pos]
        have h := (div_le_iff₀ hη0).mp hlog_c; linarith
      have hrew1 : c / (Real.log (n : ℝ)) ^ 2 = p * (1 / Real.log (n : ℝ)) := by
        dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      have hrew2 : p + p ^ 2 + p * (1 / Real.log (n : ℝ)) = p * (1 + p + 1 / Real.log (n : ℝ)) := by ring
      have hmul := mul_le_mul_of_nonneg_left (show 1 + p + 1 / Real.log (n : ℝ) ≤ 1 + η / 20 by linarith) hp_pos.le
      linarith
    have hu_sq : ((1 - η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2
        ≤ ((u_hi : ℝ) + 1) ^ 2 := by
      have hprod_le : (1 - η / 20) * Real.log (n : ℝ)
          ≤ (q + 1 / (a₀ : ℝ)) * ((u_hi : ℝ) + 1) ^ 2 / 2 := by
        have h1 : (u_hi : ℝ) * ((u_hi : ℝ) + 1) ≤ ((u_hi : ℝ) + 1) ^ 2 := by
          have : (0 : ℝ) ≤ (u_hi : ℝ) := Nat.cast_nonneg u_hi
          nlinarith only [this]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ q + 1 / (a₀ : ℝ))
        linarith
      have hstep := mul_le_mul_of_nonneg_right hq_plus_le (sq_nonneg ((u_hi : ℝ) + 1))
      have hdiv_ge : (2 * (1 - η / 20) / (1 + η / 20)) * ((Real.log (n : ℝ)) ^ 2 / c)
          ≤ ((u_hi : ℝ) + 1) ^ 2 := by
        have hcoef_pos : 0 < (c / Real.log (n : ℝ)) * (1 + η / 20) / 2 := by positivity
        rw [← mul_le_mul_iff_right₀ hcoef_pos]
        have hcan : (2 * (1 - η / 20) / (1 + η / 20)) * ((Real.log (n : ℝ)) ^ 2 / c)
              * ((c / Real.log (n : ℝ)) * (1 + η / 20) / 2)
            = (1 - η / 20) * Real.log (n : ℝ) := by
          field_simp [ne_of_gt hc0, ne_of_gt hlog_pos, ne_of_gt (by linarith : 0 < 1 + η / 20)]
        linarith
      have hcoef_le : (1 - η / 2) ^ 2 * 2 ≤ 2 * (1 - η / 20) / (1 + η / 20) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 + η / 20)]
        have hexp : (1 - η / 2) ^ 2 * 2 * (1 + η / 20) = 2 - 19 / 10 * η + 2 / 5 * η ^ 2 + 1 / 40 * η ^ 3 := by ring
        rw [hexp]
        have hsq : η ^ 2 ≤ η / 8 := by nlinarith only [hη0, hη1]
        have hcube : η ^ 3 ≤ η / 64 := by nlinarith only [hη0, hη1, hsq]
        linarith
      have hsq_eq : ((1 - η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2
          = ((1 - η / 2) ^ 2 * 2) * ((Real.log (n : ℝ)) ^ 2 / c) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsq_eq]
      exact le_trans (mul_le_mul_of_nonneg_right hcoef_le (by positivity)) hdiv_ge
    have hu1_ge : (1 - η / 2) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (u_hi : ℝ) + 1 := by
      have hsr := Real.sqrt_le_sqrt hu_sq
      have h1m : 0 ≤ 1 - η / 2 := by linarith
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsr
      exact hsr
    have h2_le_η : (2 : ℝ) ≤ (η / 2) * (Real.sqrt (2 / c) * Real.log (n : ℝ)) := by
      have h1 := (div_le_iff₀ hη0).mp hlog_c
      have hsq : (10 : ℝ) ^ 2 ≤ (2 / c) * (η * Real.log (n : ℝ)) ^ 2 := by
        have hηlog : 200 * c ≤ η * Real.log (n : ℝ) := by linarith
        have hη400 : 400 ≤ η * Real.log (n : ℝ) := by linarith
        have hηlog2 : 200 ≤ η * Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr hηlog
        have hrew : (2 / c) * (η * Real.log (n : ℝ)) ^ 2 = 2 * (η * Real.log (n : ℝ) / c) * (η * Real.log (n : ℝ)) := by ring
        rw [hrew]; nlinarith only [hη400, hηlog2]
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)] at hsr
      linarith
    have hu_cast : (uStar : ℝ) = (u_hi : ℝ) - 1 := by rw [Nat.cast_sub hu_hi_pos, Nat.cast_one]
    linarith
  · have hstep : Real.log (tiltedWeight ν q aStar) - Real.log (tiltedWeight ν q (aStar + 1))
        ≤ (q + 1 / (a₀ : ℝ)) * ((uStar : ℝ) + 1) := by
      have hst := log_tiltedWeight_step hν q aStar
      have hbase : 0 ≤ Real.log ν - Real.log (a₀ : ℝ) - q * ((a₀ : ℝ) - 1) := by
        have h1 := log_tiltedWeight_step hν q (a₀ - 1)
        rw [Nat.sub_add_cancel ha₀_pos, Nat.cast_sub ha₀_pos, Nat.cast_one] at h1
        have hle := Real.log_le_log (tiltedWeight_pos hν q (a₀ - 1)) hmode_l
        linarith
      have hlog_rat : Real.log ((aStar + 1 : ℕ) : ℝ) - Real.log (a₀ : ℝ) ≤ ((uStar : ℝ) + 1) / (a₀ : ℝ) := by
        have ha₀_rpos : (0 : ℝ) < (a₀ : ℝ) := by positivity
        rw [← Real.log_div (by positivity) (ne_of_gt ha₀_rpos)]
        have hrew : ((aStar + 1 : ℕ) : ℝ) / (a₀ : ℝ) = 1 + ((uStar : ℝ) + 1) / (a₀ : ℝ) := by
          dsimp only [aStar]; push_cast; field_simp [ne_of_gt ha₀_rpos]; ring
        rw [hrew]
        exact log_one_add_le (by
          have hnn : (0 : ℝ) ≤ ((uStar : ℝ) + 1) / (a₀ : ℝ) := by positivity
          linarith only [hnn])
      have haStar_cast : (aStar : ℝ) = (a₀ : ℝ) + (uStar : ℝ) := by dsimp only [aStar]; push_cast; rfl
      rw [haStar_cast] at hst
      have hq_exp : q * ((a₀ : ℝ) + (uStar : ℝ)) - q * ((a₀ : ℝ) - 1) = q * ((uStar : ℝ) + 1) := by ring
      have hmul : (q + 1 / (a₀ : ℝ)) * ((uStar : ℝ) + 1)
          = q * ((uStar : ℝ) + 1) + ((uStar : ℝ) + 1) / (a₀ : ℝ) := by ring
      linarith
    have harg_le : (q + 1 / (a₀ : ℝ)) * ((uStar : ℝ) + 1) ≤ 2 * Real.sqrt (2 * c) + 2 := by
      have hq_2c : q ≤ 1.1 * (c / Real.log (n : ℝ)) := by
        have hp01 : p ≤ 0.1 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
        nlinarith only [hq_hi, hp_pos, hp01]
      have h1a : 1 / (a₀ : ℝ) ≤ 0.1 * (c / Real.log (n : ℝ)) := by
        calc 1 / (a₀ : ℝ) ≤ 1 / ((1 / c) * (Real.log (n : ℝ)) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) ha₀_ge_log
          _ = (c / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ)) := by
              field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
          _ ≤ (c / Real.log (n : ℝ)) * 0.1 :=
              mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hlog_pos]; linarith) (by positivity)
          _ = 0.1 * (c / Real.log (n : ℝ)) := by ring
      have hu1_le : (uStar : ℝ) + 1 ≤ 1.2 * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
        have h1 : (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ)
            ≤ 1.15 * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right (show 1 + η ≤ 1.15 by linarith)
            (mul_nonneg (Real.sqrt_nonneg (2 / c)) hlog_pos.le)
          linarith
        linarith
      have hmul := mul_le_mul (show q + 1 / (a₀ : ℝ) ≤ 1.2 * (c / Real.log (n : ℝ)) by linarith)
        hu1_le (by positivity) (by positivity)
      have hcan : 1.2 * (c / Real.log (n : ℝ)) * (1.2 * Real.sqrt (2 / c) * Real.log (n : ℝ))
          = 1.44 * Real.sqrt (2 * c) := by
        have hsq_id : c * Real.sqrt (2 / c) = Real.sqrt (2 * c) := by
          calc c * Real.sqrt (2 / c) = Real.sqrt (c ^ 2) * Real.sqrt (2 / c) := by rw [Real.sqrt_sq hc0.le]
            _ = Real.sqrt (c ^ 2 * (2 / c)) := (Real.sqrt_mul (sq_nonneg c) _).symm
            _ = Real.sqrt (2 * c) := by congr 1; field_simp [ne_of_gt hc0]
        calc 1.2 * (c / Real.log (n : ℝ)) * (1.2 * Real.sqrt (2 / c) * Real.log (n : ℝ))
            = 1.44 * (c * Real.sqrt (2 / c)) * (Real.log (n : ℝ) / Real.log (n : ℝ)) := by ring
          _ = 1.44 * Real.sqrt (2 * c) := by rw [hsq_id, div_self (ne_of_gt hlog_pos), mul_one]
      have hsq_nn : 0 ≤ Real.sqrt (2 * c) := Real.sqrt_nonneg _
      linarith
    have hw_rat : w aStar ≤ w (aStar + 1) * Real.exp (2 * Real.sqrt (2 * c) + 2) := by
      have ha1_le : aStar + 1 ≤ n := by omega
      simp only [w, tiltedPMF, haStar_le_n, ha1_le, ↓reduceIte]
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      have hexp := Real.exp_le_exp.mpr (le_trans hstep harg_le)
      rw [Real.exp_sub, Real.exp_log (tiltedWeight_pos hν q aStar),
        Real.exp_log (tiltedWeight_pos hν q (aStar + 1))] at hexp
      have h1 := (div_le_iff₀ (tiltedWeight_pos hν q (aStar + 1))).mp hexp
      linarith
    have hmul := mul_le_mul_of_nonneg_left hw_rat (Nat.cast_nonneg k)
    have hlt' : (k : ℝ) * w (aStar + 1) ≤ B := by rw [haStar_succ_eq]; exact hu_hi_lt.le
    have hlt_exp := mul_le_mul_of_nonneg_right hlt' (Real.exp_pos (2 * Real.sqrt (2 * c) + 2)).le
    linarith

/-- Helper for `exists_lottery_class_size`: upper bound `uStar ≤ (1 + η) * √(2 / c) * log n`
from `B ≤ k * tiltedPMF n ν q (a₀ + uStar)` and Gaussian upper tail `tiltedWeight_add_le`. -/
private lemma lottery_uStar_upper {c B η : ℝ} {n k a₀ uStar : ℕ} {ν : ℝ}
    (hc0 : 0 < c) (hB1 : 1 ≤ B) (hη0 : 0 < η) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hlog_pos : 0 < Real.log (n : ℝ)) (hlog_c : (200 * c + 400) / η ≤ Real.log (n : ℝ))
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hq_pos : 0 < -Real.log (1 - c / Real.log (n : ℝ)))
    (hk_le_n : k ≤ n) (hν : 0 < ν) (ha₀_le : a₀ ≤ n) (haStar_le_n : a₀ + uStar ≤ n)
    (hmode_r : tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (a₀ + 1)
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀)
    (hwa₀_le1 : tiltedPMF n ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀ ≤ 1)
    (hB_le_kw : B ≤ (k : ℝ) * tiltedPMF n ν (-Real.log (1 - c / Real.log (n : ℝ))) (a₀ + uStar)) :
    (uStar : ℝ) ≤ (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
  set p := c / Real.log (n : ℝ)
  set q := -Real.log (1 - p)
  set w := tiltedPMF n ν q
  set aStar := a₀ + uStar
  have hZ_pos : 0 < tiltedZ n ν q := tiltedZ_pos n hν q
  have hq_lo : p ≤ q := by
    have := log_one_sub_le (show p < 1 by linarith); dsimp only [q]; linarith
  have hsqrt2c_pos : 0 < Real.sqrt (2 / c) := Real.sqrt_pos.mpr (by positivity)
  have hw_ub : w aStar ≤ Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) := by
    have hle := tiltedWeight_add_le hν hq_pos.le a₀ hmode_r uStar
    have hrat : w aStar = w a₀ * (tiltedWeight ν q aStar / tiltedWeight ν q a₀) := by
      simp only [w, tiltedPMF, haStar_le_n, ha₀_le, ↓reduceIte]
      field_simp [ne_of_gt hZ_pos, ne_of_gt (tiltedWeight_pos hν q a₀)]
    rw [hrat]
    have hdiv : tiltedWeight ν q aStar / tiltedWeight ν q a₀
        ≤ Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) :=
      (div_le_iff₀ (tiltedWeight_pos hν q a₀)).mpr (by linarith)
    calc w a₀ * (tiltedWeight ν q aStar / tiltedWeight ν q a₀)
        ≤ 1 * Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) :=
          mul_le_mul hwa₀_le1 hdiv (div_nonneg (tiltedWeight_pos hν q _).le (tiltedWeight_pos hν q a₀).le) zero_le_one
      _ = Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) := one_mul _
  have h1_le_nexp : (1 : ℝ) ≤ (n : ℝ) * Real.exp (-q / 2 * (uStar : ℝ) * ((uStar : ℝ) - 1)) :=
    le_trans hB1 (le_trans hB_le_kw (mul_le_mul (by exact_mod_cast hk_le_n) hw_ub
      (tiltedPMF_nonneg n hν q aStar) hn_pos.le))
  have hlog := Real.log_le_log zero_lt_one h1_le_nexp
  rw [Real.log_one, Real.log_mul (ne_of_gt hn_pos) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hq_u : (uStar : ℝ) * ((uStar : ℝ) - 1) ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
    have h1 : q / 2 * ((uStar : ℝ) * ((uStar : ℝ) - 1)) ≤ Real.log (n : ℝ) := by linarith
    have hq_pos' : 0 < q := hq_pos
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / q)
    have hcan : 2 / q * (q / 2 * ((uStar : ℝ) * ((uStar : ℝ) - 1))) = (uStar : ℝ) * ((uStar : ℝ) - 1) := by
      have h2q1 : 2 / q * (q / 2) = 1 := by
        calc 2 / q * (q / 2) = q / q := by ring
          _ = 1 := div_self (ne_of_gt hq_pos')
      calc 2 / q * (q / 2 * ((uStar : ℝ) * ((uStar : ℝ) - 1)))
          = (2 / q * (q / 2)) * ((uStar : ℝ) * ((uStar : ℝ) - 1)) := by ring
        _ = (uStar : ℝ) * ((uStar : ℝ) - 1) := by rw [h2q1, one_mul]
    have h2q : 2 / q ≤ (2 / c) * Real.log (n : ℝ) := by
      calc 2 / q ≤ 2 / p := div_le_div_of_nonneg_left (by norm_num) hp_pos hq_lo
        _ = (2 / c) * Real.log (n : ℝ) := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
    have h3 := mul_le_mul_of_nonneg_right h2q hlog_pos.le
    have hrew : (2 / c) * Real.log (n : ℝ) * Real.log (n : ℝ) = (2 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
    linarith
  have hu1_le : (uStar : ℝ) - 1 ≤ Real.sqrt (2 / c) * Real.log (n : ℝ) := by
    by_cases hu0 : (uStar : ℝ) - 1 ≤ 0
    · linarith [mul_pos hsqrt2c_pos hlog_pos]
    · push Not at hu0
      have hsq : ((uStar : ℝ) - 1) ^ 2 ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have : ((uStar : ℝ) - 1) ^ 2 ≤ (uStar : ℝ) * ((uStar : ℝ) - 1) := by nlinarith only [hu0]
        linarith
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hu0.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hlog_pos.le] at hsr
      exact hsr
  have h1_le_η : (1 : ℝ) ≤ η * (Real.sqrt (2 / c) * Real.log (n : ℝ)) := by
    have h1 := (div_le_iff₀ hη0).mp hlog_c
    have hsq : (10 : ℝ) ^ 2 ≤ (2 / c) * (η * Real.log (n : ℝ)) ^ 2 := by
      have hηlog : 200 * c ≤ η * Real.log (n : ℝ) := by linarith
      have hη400 : 400 ≤ η * Real.log (n : ℝ) := by linarith
      have hηlog2 : 200 ≤ η * Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr hηlog
      have hrew : (2 / c) * (η * Real.log (n : ℝ)) ^ 2 = 2 * (η * Real.log (n : ℝ) / c) * (η * Real.log (n : ℝ)) := by ring
      rw [hrew]; nlinarith only [hη400, hηlog2]
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at hsr
    linarith
  linarith

/-- Modular helper 1 for Theorem 1.3(2): constructs the lottery target class size `aStar`
where `B ≤ k * tiltedPMF n ν q aStar ≤ B * exp (2 * √(2 * c) + 2)`, `aStar > a₀ + ⌊σ₀ / 20⌋₊`,
and `aStar - a₀ = (1 ± η) * √(2 / c) * log n`. -/
private lemma exists_lottery_class_size {c B η : ℝ} {n k a₀ : ℕ} {ν : ℝ}
    (hc2 : 2 < c) (hB1 : 1 ≤ B) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8)
    (hn1000 : 1000 ≤ n) (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (_hlog_B : 100 * (Real.log B + 20) / η ≤ Real.log (n : ℝ))
    (hlog_c : (200 * c + 400) / η ≤ Real.log (n : ℝ))
    (hlog_sq : 100 * Real.log ((56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10) ≤ η * Real.log (n : ℝ))
    (hlog_n : (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 2)
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hq_pos : 0 < -Real.log (1 - c / Real.log (n : ℝ)))
    (hk_lo : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k : ℝ))
    (hk_le_n : k ≤ n) (hk_B : 20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) ≤ (k : ℝ))
    (hν : 0 < ν) (ha₀_le : a₀ ≤ n)
    (hinc : ∀ j < a₀, tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) j
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1))
    (hdec : ∀ j, a₀ ≤ j → j < n → tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) (j + 1)
      ≤ tiltedWeight ν (-Real.log (1 - c / Real.log (n : ℝ))) j)
    (ha₀_lo : 100 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))⌋₊ + 1 ≤ n)
    (hs_lo : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hs_hi : (n : ℝ) / (k : ℝ) ≤ (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2)
    (hwa₀_lo : 1 / (12 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
      ≤ tiltedPMF n ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀)
    (hwa₀_hi : tiltedPMF n ν (-Real.log (1 - c / Real.log (n : ℝ))) a₀
      ≤ 6 / (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
    (hgap : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)|
      ≤ 240 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ))))) :
    let q := -Real.log (1 - c / Real.log (n : ℝ))
    let σ₀ := 1 / Real.sqrt q
    ∃ aStar : ℕ, a₀ + ⌊σ₀ / 20⌋₊ < aStar ∧ aStar ≤ n
      ∧ tiltedPMF n ν q aStar ≤ 1 / 20
      ∧ B ≤ (k : ℝ) * tiltedPMF n ν q aStar
      ∧ (k : ℝ) * tiltedPMF n ν q aStar ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2)
      ∧ (1 - η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (aStar : ℝ) - (a₀ : ℝ)
      ∧ (aStar : ℝ) - (a₀ : ℝ) ≤ (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
  intro q σ₀
  set p := c / Real.log (n : ℝ)
  set w := tiltedPMF n ν q
  have hc0 : 0 < c := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  have hσ_le : σ₀ ≤ 2 * (Real.log (n : ℝ) / c) := by
    have h1 : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
      rw [hσ₀_sq]
      calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
        _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
    have h2 : σ₀ ≤ σ₀ ^ 2 + 1 := by nlinarith only [sq_nonneg (σ₀ - 1)]
    have h3 : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
    linarith
  have hσ₀_ge6 : 6 ≤ σ₀ := by
    dsimp only [σ₀]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_pos)]
    have hsq : Real.sqrt q ≤ 1 / 6 := by
      rw [Real.sqrt_le_iff]; constructor; norm_num
      have hp_sm : p ≤ 1 / 100 := by dsimp only [p]; rw [div_le_iff₀ hlog_pos]; linarith
      linarith
    linarith
  have ha₀_pos : 1 ≤ a₀ := by
    have h1 : (1 : ℝ) ≤ σ₀ ^ 2 := by nlinarith only [hσ₀_ge6]
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by linarith
    exact_mod_cast this
  have hmode_l : tiltedWeight ν q (a₀ - 1) ≤ tiltedWeight ν q a₀ := by
    have h1 := hinc (a₀ - 1) (by omega); rwa [Nat.sub_add_cancel ha₀_pos] at h1
  have hmode_r : tiltedWeight ν q (a₀ + 1) ≤ tiltedWeight ν q a₀ := by
    have : a₀ < n := by omega
    exact hdec a₀ le_rfl this
  have hwa₀_le1 : w a₀ ≤ 1 := by
    have hwa₀_hi' : w a₀ ≤ 6 / σ₀ := hwa₀_hi
    have h1 : 6 / σ₀ ≤ 1 := (div_le_one hσ₀_pos).mpr hσ₀_ge6
    linarith
  have hZ_pos : 0 < tiltedZ n ν q := tiltedZ_pos n hν q
  have hsqrt2c_pos : 0 < Real.sqrt (2 / c) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2c_le1 : Real.sqrt (2 / c) ≤ 1 := by
    rw [Real.sqrt_le_one]; rw [div_le_one hc0]; linarith
  -- Bound `a₀`: `(1 / c) * (log n)^2 ≤ a₀ ≤ (3 / c) * (log n)^2`
  have h240_le : 240 * σ₀ ≤ (0.3 / c) * (Real.log (n : ℝ)) ^ 2 := by
    have h2 : 240 * σ₀ ≤ 480 * (Real.log (n : ℝ) / c) := by linarith
    have hrew : (0.3 / c) * (Real.log (n : ℝ)) ^ 2 = 0.3 * Real.log (n : ℝ) * (Real.log (n : ℝ) / c) := by ring
    rw [hrew]
    have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
    have hlog2000 : 1600 ≤ Real.log (n : ℝ) := by
      have h1 := (div_le_iff₀ hη0).mp hlog_c; linarith
    nlinarith only [h2, hlog2000, hnn]
  have ha₀_ge_log : (1 / c) * (Real.log (n : ℝ)) ^ 2 ≤ (a₀ : ℝ) := by
    have hgap' : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)| ≤ 240 * σ₀ := hgap
    have h1 : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 - (0.3 / c) * (Real.log (n : ℝ)) ^ 2
        = (1 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
    linarith [(abs_le.mp hgap').2]
  have ha₀_ub : (a₀ : ℝ) ≤ (3 / c) * (Real.log (n : ℝ)) ^ 2 := by
    have hgap' : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)| ≤ 240 * σ₀ := hgap
    have h1 : (2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (0.3 / c) * (Real.log (n : ℝ)) ^ 2
        ≤ (3 / c) * (Real.log (n : ℝ)) ^ 2 := by
      have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
      have hrew : (3 / c) * (Real.log (n : ℝ)) ^ 2 - ((2.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 + (0.3 / c) * (Real.log (n : ℝ)) ^ 2)
          = 0.4 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
      linarith
    linarith [(abs_le.mp hgap').1]
  -- Existence of `u_max = ⌊2 * √(2 / c) * log n⌋₊` with `a₀ + u_max ≤ n` and `k * w (a₀ + u_max) < B`:
  set u_max := ⌊2 * Real.sqrt (2 / c) * Real.log (n : ℝ)⌋₊
  have ha₀_umax_le : a₀ + u_max ≤ n := by
    have hu_le : (u_max : ℝ) ≤ 2 * Real.sqrt (2 / c) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have h2_le : 2 * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : Real.sqrt (2 / c) ≤ Real.log (n : ℝ) / c := by
        have hlc : 1 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      have hrew : 2 * (Real.log (n : ℝ) / c * Real.log (n : ℝ)) = (2 / c) * (Real.log (n : ℝ)) ^ 2 := by ring
      nlinarith only [hmul, hrew]
    have hsum_r : ((a₀ + u_max : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h5 : (3 / c) * (Real.log (n : ℝ)) ^ 2 + (2 / c) * (Real.log (n : ℝ)) ^ 2
          ≤ (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 := by
        have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
        have hrew : (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2
            - ((3 / c) * (Real.log (n : ℝ)) ^ 2 + (2 / c) * (Real.log (n : ℝ)) ^ 2)
            = 5 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
        linarith
      linarith
    exact_mod_cast hsum_r
  have h1_le_005 : (1 : ℝ) ≤ 0.05 * (Real.sqrt (2 / c) * Real.log (n : ℝ)) := by
    have h1 : 200 ≤ Real.sqrt (2 / c) * Real.log (n : ℝ) := by
      have hsq : (200 : ℝ) ^ 2 ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
        have hrew : (2 / c) * (Real.log (n : ℝ)) ^ 2 = 2 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
        rw [hrew]; nlinarith only [hlc, hlog_ge1, hc0]
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hlog_pos.le] at hsr
      exact hsr
    linarith
  have hex : ∃ u : ℕ, u ≤ u_max ∧ (k : ℝ) * w (a₀ + u) < B := by
    refine ⟨u_max, le_rfl, ?_⟩
    have humax_ge : 1.9 * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (u_max : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2 * Real.sqrt (2 / c) * Real.log (n : ℝ))
      linarith
    have humax1_ge : 1.8 * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (u_max : ℝ) - 1 := by linarith
    have hw_ub : w (a₀ + u_max) ≤ Real.exp (-q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1)) := by
      have hle := tiltedWeight_add_le hν hq_pos.le a₀ hmode_r u_max
      have hrat : w (a₀ + u_max) = w a₀ * (tiltedWeight ν q (a₀ + u_max) / tiltedWeight ν q a₀) := by
        simp only [w, tiltedPMF, ha₀_umax_le, ha₀_le, ↓reduceIte]
        field_simp [ne_of_gt hZ_pos, ne_of_gt (tiltedWeight_pos hν q a₀)]
      rw [hrat]
      have hdiv : tiltedWeight ν q (a₀ + u_max) / tiltedWeight ν q a₀
          ≤ Real.exp (-q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1)) :=
        (div_le_iff₀ (tiltedWeight_pos hν q a₀)).mpr (by linarith)
      calc w a₀ * (tiltedWeight ν q (a₀ + u_max) / tiltedWeight ν q a₀)
          ≤ 1 * Real.exp (-q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1)) :=
            mul_le_mul hwa₀_le1 hdiv (div_nonneg (tiltedWeight_pos hν q _).le (tiltedWeight_pos hν q a₀).le) zero_le_one
        _ = Real.exp (-q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1)) := one_mul _
    have hexp_arg : 2 * Real.log (n : ℝ) ≤ q / 2 * (u_max : ℝ) * ((u_max : ℝ) - 1) := by
      have hprod := mul_le_mul humax_ge humax1_ge (by positivity) (by positivity)
      have hsq : (1.9 * Real.sqrt (2 / c) * Real.log (n : ℝ)) * (1.8 * Real.sqrt (2 / c) * Real.log (n : ℝ))
          = 3.42 * (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
        have h1 : Real.sqrt (2 / c) * Real.sqrt (2 / c) = 2 / c := Real.mul_self_sqrt (by positivity)
        calc (1.9 * Real.sqrt (2 / c) * Real.log (n : ℝ)) * (1.8 * Real.sqrt (2 / c) * Real.log (n : ℝ))
            = 3.42 * (Real.sqrt (2 / c) * Real.sqrt (2 / c)) * (Real.log (n : ℝ)) ^ 2 := by ring
          _ = 3.42 * (2 / c) * (Real.log (n : ℝ)) ^ 2 := by rw [h1]
      have hmul := mul_le_mul (show p / 2 ≤ q / 2 by linarith) (hsq ▸ hprod) (by positivity) (by positivity)
      have hcan : p / 2 * (3.42 * (2 / c) * (Real.log (n : ℝ)) ^ 2) = 3.42 * Real.log (n : ℝ) := by
        dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      linarith
    have hw_n2 : w (a₀ + u_max) ≤ 1 / (n : ℝ) ^ 2 := by
      calc w (a₀ + u_max) ≤ Real.exp (-(2 * Real.log (n : ℝ))) := le_trans hw_ub (Real.exp_le_exp.mpr (by linarith))
        _ = 1 / (n : ℝ) ^ 2 := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_natCast_mul, Real.exp_log hn_pos, one_div]
    have hkn : (k : ℝ) * w (a₀ + u_max) ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul (by exact_mod_cast hk_le_n) hw_n2 (tiltedPMF_nonneg n hν q _) hn_pos.le
    have hcan : (n : ℝ) * (1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
    have h1n : 1 / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n)
    linarith
  -- Let `u_hi := Nat.find hex`, verify `1 ≤ u_hi`, set `uStar := u_hi - 1`, `aStar := a₀ + uStar`!
  set u_hi := Nat.find hex
  have hu_hi_spec : u_hi ≤ u_max ∧ (k : ℝ) * w (a₀ + u_hi) < B := Nat.find_spec hex
  have hk_wa₀_ge : B ≤ (k : ℝ) * w a₀ := by
    have h1 : (k : ℝ) * (1 / (12 * σ₀)) ≤ (k : ℝ) * w a₀ :=
      mul_le_mul_of_nonneg_left hwa₀_lo (Nat.cast_nonneg k)
    have h2 : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) ≤ (k : ℝ) * (1 / (12 * σ₀)) := by
      have hden : 12 * σ₀ ≤ 24 * (Real.log (n : ℝ) / c) := by linarith
      have hinv : 1 / (24 * (Real.log (n : ℝ) / c)) ≤ 1 / (12 * σ₀) :=
        one_div_le_one_div_of_le (by positivity) hden
      have hmul := mul_le_mul hk_lo hinv (by positivity) (by positivity)
      have hcan : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) * (1 / (24 * (Real.log (n : ℝ) / c)))
          = (n : ℝ) / ((55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) := by
        field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]; ring
      have hle : (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
          ≤ (n : ℝ) / ((55.2 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hc0.le 2)) (by positivity))
      linarith
    have hB_le : B ≤ (n : ℝ) / ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h1' : Real.log (B * ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)) ≤ Real.log (n : ℝ) := by
        have hrew : B * ((56 / c ^ 2) * (Real.log (n : ℝ)) ^ 3)
            ≤ (56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10 := by linarith
        have hlog_le := Real.log_le_log (by positivity) hrew
        nlinarith only [hlog_sq, hlog_le, hη1, hlog_pos]
      have hexp := Real.exp_le_exp.mpr h1'
      rw [Real.exp_log (by positivity), Real.exp_log hn_pos] at hexp
      exact hexp
    linarith
  have hu_hi_pos : 1 ≤ u_hi := by
    by_contra h0; push Not at h0
    have hz : u_hi = 0 := by omega
    have hlt := hu_hi_spec.2
    rw [hz, Nat.add_zero] at hlt
    linarith
  set uStar := u_hi - 1
  set aStar := a₀ + uStar
  have haStar_le_n : aStar ≤ n := by omega
  have haStar_succ_eq : aStar + 1 = a₀ + u_hi := by omega
  have hB_le_kw : B ≤ (k : ℝ) * w aStar := by
    have hnot := Nat.find_min hex (show uStar < u_hi by omega)
    by_contra hlt; push Not at hlt
    exact hnot ⟨by omega, hlt⟩
  -- Upper bound on `uStar`: `uStar ≤ (1 + η) * √(2 / c) * log n`
  have huStar_ub : (uStar : ℝ) ≤ (1 + η) * Real.sqrt (2 / c) * Real.log (n : ℝ) :=
    lottery_uStar_upper hc0 hB1 hη0 hn_pos hlog_pos hlog_c hp_pos hp_half hq_pos hk_le_n hν
      ha₀_le haStar_le_n hmode_r hwa₀_le1 hB_le_kw
  have ⟨huStar_lb, hkw_ub⟩ := lottery_uStar_lower_and_step hc0 hB1 hη0 hη1 hn_pos hlog_ge1 hlog_c hlog_sq
    hp_pos hp_half hq_pos hk_lo hν ha₀_pos ha₀_le ha₀_ge_log hu_hi_pos (by omega) hmode_l hwa₀_lo
    hu_hi_spec.2 huStar_ub
  have hwas_le : w aStar ≤ 1 / 20 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_B
    have hkw_ub' : (k : ℝ) * w aStar ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2) := hkw_ub
    have h1 : (k : ℝ) * w aStar ≤ (k : ℝ) * (1 / 20) := by linarith only [hkw_ub', hk_B]
    exact (mul_le_mul_iff_right₀ hk_pos).mp h1
  have hfar : a₀ + ⌊σ₀ / 20⌋₊ < aStar := by
    have hfl : (⌊σ₀ / 20⌋₊ : ℝ) ≤ σ₀ / 20 := Nat.floor_le (by positivity)
    have hσ_lt : σ₀ / 20 + 1 < (uStar : ℝ) := by
      have hσ_sq : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
        rw [hσ₀_sq]
        calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
          _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
      have hσ_sr : σ₀ ≤ Real.sqrt (Real.log (n : ℝ) / c) := by
        have := Real.sqrt_le_sqrt hσ_sq; rwa [Real.sqrt_sq hσ₀_pos.le] at this
      have h1 : Real.sqrt (Real.log (n : ℝ) / c) ≤ Real.sqrt (2 / c) * Real.log (n : ℝ) := by
        calc Real.sqrt (Real.log (n : ℝ) / c)
            ≤ Real.sqrt (2 / c * (Real.log (n : ℝ)) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have hrew : 2 / c * (Real.log (n : ℝ)) ^ 2 = 2 * Real.log (n : ℝ) * (Real.log (n : ℝ) / c) := by ring
              rw [hrew]; have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
              nlinarith only [hlog_ge1, hc0, hnn]
          _ = Real.sqrt (2 / c) * Real.sqrt ((Real.log (n : ℝ)) ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 / c) * Real.log (n : ℝ) := by rw [Real.sqrt_sq hlog_pos.le]
      have huStar_lb' : (1 - η) * (Real.sqrt (2 / c) * Real.log (n : ℝ)) ≤ (uStar : ℝ) := by
        have hcast : (uStar : ℝ) = ((u_hi - 1 : ℕ) : ℝ) := rfl
        linarith only [huStar_lb, hcast]
      have hX_pos : 0 < Real.sqrt (2 / c) * Real.log (n : ℝ) := mul_pos hsqrt2c_pos hlog_pos
      have h78 : (7 / 8 : ℝ) * (Real.sqrt (2 / c) * Real.log (n : ℝ)) ≤ (uStar : ℝ) := by
        nlinarith only [huStar_lb', hη1, hX_pos]
      linarith only [h78, hσ_sr, h1, h1_le_005, hX_pos]
    have hnat : ⌊σ₀ / 20⌋₊ < uStar := by exact_mod_cast (show (⌊σ₀ / 20⌋₊ : ℝ) < (uStar : ℝ) by linarith only [hfl, hσ_lt])
    omega
  refine ⟨aStar, hfar, haStar_le_n, hwas_le, hB_le_kw, hkw_ub, ?_, ?_⟩
  · have hcast : (aStar : ℝ) - (a₀ : ℝ) = (uStar : ℝ) := by dsimp only [aStar]; push_cast; ring
    linarith
  · have hcast : (aStar : ℝ) - (a₀ : ℝ) = (uStar : ℝ) := by dsimp only [aStar]; push_cast; ring
    linarith

/-- Modular helper 2 for Theorem 1.3(2): exact exponential upper bound on `E[I_{aStar}]`!
Shows `(n.choose aStar) * (1 - p)^{C(aStar, 2)} ≤ exp (-(√(c / 2) - 1 - ε / 2) * s)`. -/
private lemma indepSetCount_lottery_exp_le {c ε η : ℝ} {n k a₀ aStar : ℕ}
    (hc2 : 2 < c) (hε0 : 0 < ε) (hε1 : ε ≤ Real.sqrt (c / 2) - 1) (hη0 : 0 < η)
    (hη_ε : 2 * η * Real.sqrt (c / 2) ≤ ε / 4)
    (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ))
    (hlog_ε : (20 * c + 80) / Real.log (n : ℝ) ≤ ε / 4)
    (hlog_η2 : (120000 : ℝ) / η ^ 2 ≤ Real.log (n : ℝ))
    (hp_pos : 0 < c / Real.log (n : ℝ)) (hp_half : c / Real.log (n : ℝ) ≤ 1 / 2)
    (hbal : |-Real.log (1 - c / Real.log (n : ℝ)) * ((n : ℝ) / (k : ℝ)) / 2
        - (Real.log (n : ℝ) - Real.log ((n : ℝ) / (k : ℝ)))| ≤ (14 * c + 60) / Real.log (n : ℝ))
    (hgap : |(n : ℝ) / (k : ℝ) - (a₀ : ℝ)|
      ≤ 240 * (1 / Real.sqrt (-Real.log (1 - c / Real.log (n : ℝ)))))
    (hu_lb : (1 - η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (aStar : ℝ) - (a₀ : ℝ))
    (haStar_le_n : aStar ≤ n) :
    (n.choose aStar : ℝ) * (1 - c / Real.log (n : ℝ)) ^ (aStar.choose 2)
      ≤ Real.exp (-(Real.sqrt (c / 2) - 1 - ε / 2) * ((n : ℝ) / (k : ℝ))) := by
  set p := c / Real.log (n : ℝ)
  set q := -Real.log (1 - p)
  set σ₀ := 1 / Real.sqrt q
  set s := (n : ℝ) / (k : ℝ)
  have hc0 : 0 < c := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [log_one_sub_le (by linarith : p < 1)]
  have hq_hi : q ≤ p + p ^ 2 := by dsimp only [q]; linarith [le_log_one_sub_quad hp_pos.le hp_half]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_le2p : q ≤ 2 * p := by nlinarith only [hq_hi, hp_pos, hp_half]
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀_sq : σ₀ ^ 2 = 1 / q := by dsimp only [σ₀]; rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
  -- Show `240 * σ₀ ≤ η * √(2 / c) * log n` so `aStar - s ≥ (1 - 2 * η) * √(2 / c) * log n`!
  have h240_le : 240 * σ₀ ≤ η * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
    have hσ_sq : σ₀ ^ 2 ≤ Real.log (n : ℝ) / c := by
      rw [hσ₀_sq]
      calc 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp_pos hq_lo
        _ = Real.log (n : ℝ) / c := by dsimp only [p]; field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
    have hsq_le : (240 * σ₀) ^ 2 ≤ (η * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2 := by
      have h1 : (240 * σ₀) ^ 2 ≤ 57600 * (Real.log (n : ℝ) / c) := by
        have : (240 * σ₀) ^ 2 = 57600 * σ₀ ^ 2 := by ring
        linarith
      have h2 : (η * Real.sqrt (2 / c) * Real.log (n : ℝ)) ^ 2
          = 2 * (η ^ 2 * Real.log (n : ℝ)) * (Real.log (n : ℝ) / c) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h3 : 57600 ≤ 2 * (η ^ 2 * Real.log (n : ℝ)) := by
        have h1 := (div_le_iff₀ (pow_pos hη0 2)).mp hlog_η2
        linarith
      have hnn : 0 ≤ Real.log (n : ℝ) / c := by positivity
      nlinarith only [h1, h2, h3, hnn]
    have hsr := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsr
    exact hsr
  have has_diff : (1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ) ≤ (aStar : ℝ) - s := by
    have hgap' : |s - (a₀ : ℝ)| ≤ 240 * σ₀ := hgap
    linarith [(abs_le.mp hgap').2]
  have h1m2η : 0 < 1 - 2 * η := by
    have hsq : 1 < Real.sqrt (c / 2) := by rw [Real.lt_sqrt zero_le_one]; linarith
    nlinarith only [hη_ε, hε1, hsq, hη0]
  have hs_le_aStar : s ≤ (aStar : ℝ) := by
    have hpos : 0 < (1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by positivity
    linarith
  have haStar_pos : 1 ≤ aStar := by
    have haStar_ge : (1 : ℝ) ≤ (aStar : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ) := by
        have hsq : (2 : ℝ) ^ 2 ≤ (2 / c) * (Real.log (n : ℝ)) ^ 2 := by
          have hlc : 1000 ≤ Real.log (n : ℝ) / c := (le_div_iff₀ hc0).mpr (by linarith)
          have hrew : (2 / c) * (Real.log (n : ℝ)) ^ 2 = 2 * (Real.log (n : ℝ) / c) * Real.log (n : ℝ) := by ring
          rw [hrew]; nlinarith only [hlc, hlog_ge1, hc0]
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hlog_pos.le] at hsr
        have h1m : (1 / 2 : ℝ) ≤ 1 - 2 * η := by
          have hsqc : 1 < Real.sqrt (c / 2) := by rw [Real.lt_sqrt zero_le_one]; linarith
          nlinarith only [hη_ε, hε1, hsqc, hη0]
        nlinarith only [hsr, h1m]
      linarith
    exact_mod_cast haStar_ge
  have hch_pos : (0 : ℝ) < (n.choose aStar : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos haStar_le_n)
  have hEI_pos : 0 < (n.choose aStar : ℝ) * (1 - p) ^ (aStar.choose 2) :=
    mul_pos hch_pos (pow_pos h1p_pos _)
  rw [← Real.exp_log hEI_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul (ne_of_gt hch_pos) (pow_pos h1p_pos _).ne', Real.log_pow]
  -- `log C(n, aStar) ≤ aStar * (log n - log aStar + 1)`
  have hlog_ch : Real.log (n.choose aStar : ℝ) ≤ (aStar : ℝ) * (Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1) := by
    have hch_ub := choose_le_pow_div_factorial n aStar
    have hst := Stirling.le_factorial_stirling aStar
    have haStar_rpos : (0 : ℝ) < (aStar : ℝ) := Nat.cast_pos.mpr haStar_pos
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (aStar : ℝ)) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (aStar : ℝ) := by exact_mod_cast haStar_pos
      nlinarith only [Real.pi_gt_three, h1]
    have hfac_ge : ((aStar : ℝ) / Real.exp 1) ^ aStar ≤ (aStar.factorial : ℝ) := by
      have hnn : 0 ≤ ((aStar : ℝ) / Real.exp 1) ^ aStar := by positivity
      have := mul_le_mul_of_nonneg_right hsq1 hnn
      linarith
    have hlog_fac : (aStar : ℝ) * Real.log (aStar : ℝ) - (aStar : ℝ) ≤ Real.log (aStar.factorial : ℝ) := by
      have hl := Real.log_le_log (by positivity) hfac_ge
      rw [Real.log_pow, Real.log_div (ne_of_gt haStar_rpos) (Real.exp_pos 1).ne', Real.log_exp] at hl
      linarith
    have hl := Real.log_le_log hch_pos hch_ub
    rw [Real.log_div (pow_pos hn_pos _).ne' (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', Real.log_pow] at hl
    linarith
  have hlog_1p : ((aStar.choose 2 : ℕ) : ℝ) * Real.log (1 - p)
      = -q * (aStar : ℝ) * ((aStar : ℝ) - 1) / 2 := by
    rw [choose_two_cast]; dsimp only [q]; ring
  rw [hlog_1p]
  have hlog_a_ge : Real.log s ≤ Real.log (aStar : ℝ) := Real.log_le_log hs_pos hs_le_aStar
  have hbrack : Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1 - q * ((aStar : ℝ) - 1) / 2
      ≤ -(Real.sqrt (c / 2) - 1 - ε / 2) := by
    have hbal_ub : Real.log (n : ℝ) - Real.log s - q * s / 2 ≤ (14 * c + 60) / Real.log (n : ℝ) := by
      have hbal' : |q * s / 2 - (Real.log (n : ℝ) - Real.log s)| ≤ (14 * c + 60) / Real.log (n : ℝ) := hbal
      linarith [(abs_le.mp hbal').1]
    have hqu : (1 - 2 * η) * Real.sqrt (c / 2) ≤ q * ((aStar : ℝ) - s) / 2 := by
      have h1 := mul_le_mul (show p / 2 ≤ q / 2 by linarith) has_diff (by positivity) (by positivity)
      have hcan : p / 2 * ((1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ))
          = (1 - 2 * η) * Real.sqrt (c / 2) := by
        have hsq_id : c / 2 * Real.sqrt (2 / c) = Real.sqrt (c / 2) := by
          conv_lhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ c / 2), ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; field_simp [ne_of_gt hc0]
        calc p / 2 * ((1 - 2 * η) * Real.sqrt (2 / c) * Real.log (n : ℝ))
            = (1 - 2 * η) * (c / 2 * Real.sqrt (2 / c)) * (Real.log (n : ℝ) / Real.log (n : ℝ)) := by
              dsimp only [p]; ring
          _ = (1 - 2 * η) * Real.sqrt (c / 2) := by rw [hsq_id, div_self (ne_of_gt hlog_pos), mul_one]
      linarith
    have hq2 : q / 2 ≤ c / Real.log (n : ℝ) := by dsimp only [p] at hq_le2p; linarith
    have herr : (14 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ) ≤ ε / 4 := by
      have h1 : (14 * c + 60) / Real.log (n : ℝ) + c / Real.log (n : ℝ) ≤ (20 * c + 80) / Real.log (n : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
      linarith
    have hsplit : q * ((aStar : ℝ) - 1) / 2 = q * s / 2 + q * ((aStar : ℝ) - s) / 2 - q / 2 := by ring
    linarith
  have hneg : -(Real.sqrt (c / 2) - 1 - ε / 2) ≤ 0 := by linarith
  have hmul1 : (aStar : ℝ) * (Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1 - q * ((aStar : ℝ) - 1) / 2)
      ≤ (aStar : ℝ) * (-(Real.sqrt (c / 2) - 1 - ε / 2)) :=
    mul_le_mul_of_nonneg_left hbrack (Nat.cast_nonneg aStar)
  have hmul2 : (aStar : ℝ) * (-(Real.sqrt (c / 2) - 1 - ε / 2))
      ≤ s * (-(Real.sqrt (c / 2) - 1 - ε / 2)) :=
    mul_le_mul_of_nonpos_right hs_le_aStar hneg
  have hrew : (aStar : ℝ) * (Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1) - q * (aStar : ℝ) * ((aStar : ℝ) - 1) / 2
      = (aStar : ℝ) * (Real.log (n : ℝ) - Real.log (aStar : ℝ) + 1 - q * ((aStar : ℝ) - 1) / 2) := by ring
  linarith

/-- Pointwise Markov bound for the high-multiplicity coloring tail `{σ ∈ boundedColorings n k n | M₀ < m_a(σ)}`. -/
private lemma markov_high_classCount_le {n k a M₀ : ℕ} (ha : 1 ≤ a) (G : SimpleGraph (Fin n)) :
    (M₀ : ℝ) * (coloringSubsetCount
        ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G : ℝ)
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          (withClassCount (boundedColorings n k n) S G : ℝ) := by
  have hnat :
      M₀ * coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            withClassCount (boundedColorings n k n) S G := by
    have hrhs :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            withClassCount (boundedColorings n k n) S G
          = ∑ σ ∈ (boundedColorings n k n).filter (isProperMap G), classCountOfSize σ a := by
      simp_rw [withClassCount, Finset.card_eq_sum_ones]
      trans (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∑ σ ∈ (boundedColorings n k n).filter (isProperMap G),
            if ∃ c : Fin k, colorClassFinset σ c = S then 1 else 0)
      · refine Finset.sum_congr rfl fun S _ => ?_
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hp : isProperMap G σ <;> by_cases he : ∃ c : Fin k, colorClassFinset σ c = S <;>
          simp [hp, he]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        unfold classCountOfSize
        symm
        refine Finset.card_bij (fun c _ => colorClassFinset σ c) ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter] at hc ⊢; rw [Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, hc.2⟩, c, rfl⟩
        · intro c₁ hc₁ c₂ _ heq
          have hcard₁ : (colorClassFinset σ c₁).card = a := (Finset.mem_filter.mp hc₁).2
          rcases Finset.card_pos.mp (by omega : 0 < (colorClassFinset σ c₁).card) with ⟨v, hv⟩
          have hv2 : v ∈ colorClassFinset σ c₂ := heq ▸ hv
          exact ((Finset.mem_filter.mp hv).2).symm.trans (Finset.mem_filter.mp hv2).2
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rcases hS.2 with ⟨c, rfl⟩
          exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hS.1.2⟩, rfl⟩
    rw [hrhs]
    set A_hi := ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)).filter (isProperMap G)
    have hsub : A_hi ⊆ (boundedColorings n k n).filter (isProperMap G) := by
      intro σ hσ; simp only [A_hi, Finset.mem_filter] at hσ ⊢; exact ⟨hσ.1.1, hσ.2⟩
    calc M₀ * coloringSubsetCount ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G
        = ∑ _σ ∈ A_hi, M₀ := by unfold coloringSubsetCount; rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ σ ∈ A_hi, classCountOfSize σ a :=
          Finset.sum_le_sum fun σ hσ => Nat.le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      _ ≤ ∑ σ ∈ (boundedColorings n k n).filter (isProperMap G), classCountOfSize σ a :=
          Finset.sum_le_sum_of_subset hsub
  exact_mod_cast hnat

/-- Pointwise decomposition of `A` into retained `1 ≤ m_a ≤ M₀`, zero-multiplicity `m_a = 0`,
and high-multiplicity `M₀ < m_a`. -/
private lemma coloringSubsetCount_le_split {n k a M₀ : ℕ}
    (A : Finset (Fin n → Fin k)) (G : SimpleGraph (Fin n)) :
    (coloringSubsetCount A G : ℝ)
      ≤ (coloringSubsetCount (A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)) G : ℝ)
        + (coloringSubsetCount ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)) G : ℝ)
        + (coloringSubsetCount ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G : ℝ) := by
  have hnat :
      coloringSubsetCount A G
        ≤ coloringSubsetCount (A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)) G
          + coloringSubsetCount ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)) G
          + coloringSubsetCount ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)) G := by
    have hbdd_univ : boundedColorings n k n = Finset.univ := by
      ext σ; simp only [boundedColorings, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro c
      calc (colorClassFinset σ c).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    unfold coloringSubsetCount
    have hsub : A.filter (isProperMap G)
        ⊆ (A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)).filter (isProperMap G)
          ∪ ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)).filter (isProperMap G)
          ∪ ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)).filter (isProperMap G) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      rw [hbdd_univ]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h0 : classCountOfSize σ a = 0
      · left; right; exact ⟨h0, hσ.2⟩
      · by_cases hM : classCountOfSize σ a ≤ M₀
        · left; left; exact ⟨⟨hσ.1, by omega, hM⟩, hσ.2⟩
        · right; exact ⟨by omega, hσ.2⟩
    calc (A.filter (isProperMap G)).card
        ≤ (((A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)).filter (isProperMap G)
            ∪ ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)).filter (isProperMap G))
            ∪ ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)).filter (isProperMap G)).card :=
          Finset.card_le_card hsub
      _ ≤ ((A.filter (fun σ => 1 ≤ classCountOfSize σ a ∧ classCountOfSize σ a ≤ M₀)).filter (isProperMap G)
            ∪ ((boundedColorings n k n).filter (fun σ => classCountOfSize σ a = 0)).filter (isProperMap G)).card
          + (((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ a)).filter (isProperMap G)).card :=
          Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  exact_mod_cast hnat

/-- Modular helper 3 for Theorem 1.3(2): proves both zero-multiplicity and high-multiplicity
tails are `≤ (c₀ / 4) * Y_all_mean`, yielding `(c₀ / 2) * Y_all_mean ≤ E[Y_{A'}]`. -/
private lemma part2_tail_retention_helper {c c₀ B p ν : ℝ} {n k a₀ aStar M₀ : ℕ}
    (hc₀ : 0 < c₀) (hp0 : 0 ≤ p) (hp_lt1 : p < 1)
    (hq_pos : 0 < -Real.log (1 - p)) (hq1 : -Real.log (1 - p) ≤ 1 / 10000)
    (hk_big : (10 : ℕ) ^ 94 + 10 ≤ k) (hν_pos : 0 < ν) (hM₀_pos : 0 < M₀)
    (hν_mean : finMean n (tiltedPMF n ν (-Real.log (1 - p))) = (n : ℝ) / (k : ℝ))
    (ha₀_le : a₀ ≤ n) (haStar_far : a₀ + ⌊1 / Real.sqrt (-Real.log (1 - p)) / 20⌋₊ < aStar)
    (haStar_le_n : aStar ≤ n)
    (hinc : ∀ j < a₀, tiltedWeight ν (-Real.log (1 - p)) j ≤ tiltedWeight ν (-Real.log (1 - p)) (j + 1))
    (hdec : ∀ j, a₀ ≤ j → j < n → tiltedWeight ν (-Real.log (1 - p)) (j + 1) ≤ tiltedWeight ν (-Real.log (1 - p)) j)
    (ha₀_lo : 100 * (1 / Real.sqrt (-Real.log (1 - p))) ^ 2 ≤ (a₀ : ℝ))
    (ha₀_hi : a₀ + ⌊1 / Real.sqrt (-Real.log (1 - p))⌋₊ + 1 ≤ n)
    (hhigh_k : Real.sqrt (k : ℝ) * (1 / Real.sqrt (-Real.log (1 - p))) * (3 / 4 : ℝ) ^ k ≤ 1 / 1600)
    (hhigh_km1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * (1 / Real.sqrt (-Real.log (1 - p))) * (3 / 4 : ℝ) ^ (k - 1) ≤ 1 / 1600)
    (hwas_le : tiltedPMF n ν (-Real.log (1 - p)) aStar ≤ 1 / 20)
    (hB_log : Real.log (8 * (10 : ℝ) ^ 10 / c₀) + 1 ≤ B)
    (hB_le_kw : B ≤ (k : ℝ) * tiltedPMF n ν (-Real.log (1 - p)) aStar)
    (hkw_ub : (k : ℝ) * tiltedPMF n ν (-Real.log (1 - p)) aStar ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2))
    (hM₀_ge : (16 * (10 : ℝ) ^ 10 / c₀) * B * Real.exp (2 * Real.sqrt (2 * c) + 2) ≤ (M₀ : ℝ))
    (A : Finset (Fin n → Fin k))
    (hret : c₀ * gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      ≤ gnpExp n p (fun G => (coloringSubsetCount A G : ℝ))) :
    0 < gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
      ∧ (c₀ / 2) * gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
          ≤ gnpExp n p (fun G => (coloringSubsetCount
              (A.filter (fun σ => 1 ≤ classCountOfSize σ aStar ∧ classCountOfSize σ aStar ≤ M₀)) G : ℝ)) := by
  set q := -Real.log (1 - p)
  set σ₀ := 1 / Real.sqrt q
  set Y_all_mean := gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ))
  have hp1 : p ≤ 1 := hp_lt1.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hskm1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsk_half : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt ((k - 1 : ℕ) : ℝ) := by
    have h1 : (k : ℝ) / 4 ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num] at h2
  have hshift0 : |(n : ℝ) - (k : ℝ) * finMean n (tiltedPMF n ν q)|
      ≤ (1 / (10 : ℝ) ^ 21) * Real.sqrt (k : ℝ) * σ₀ := by
    rw [hν_mean, mul_div_cancel₀ (n : ℝ) hk_pos.ne', sub_self, abs_zero]; positivity
  have hlo_k := tiltedPMF_lclt_lower (k := k) (by omega) hν_pos hq_pos hq1
    ha₀_le hinc hdec ha₀_lo ha₀_hi hhigh_k hshift0
  have hdel_up := deleteAtomPMF_tilted_lclt_upper (k := k) (by omega) hν_pos hq_pos hq1
    ha₀_le haStar_le_n hinc hdec ha₀_lo ha₀_hi haStar_far hwas_le n
  have hup_km1 := tiltedPMF_lclt_upper (k := k - 1) (by omega) hν_pos hq_pos hq1
    ha₀_le hinc hdec ha₀_lo ha₀_hi (n - aStar)
  have hsp_pos : 0 < sumProb n k (tiltedPMF n ν q) n := lt_of_lt_of_le (by positivity) hlo_k
  have hdel_rat : sumProb n k (deleteAtomPMF (tiltedPMF n ν q) aStar) n
      / sumProb n k (tiltedPMF n ν q) n ≤ 2 * (10 : ℝ) ^ 10 := by
    have htail : (3 / 4 : ℝ) ^ k ≤ (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      rw [le_div_iff₀ (mul_pos hsk_pos hσ₀_pos)]
      have h1 : (3 / 4 : ℝ) ^ k * (Real.sqrt (k : ℝ) * σ₀) = Real.sqrt (k : ℝ) * σ₀ * (3 / 4 : ℝ) ^ k := by ring
      linarith
    have hnum : sumProb n k (deleteAtomPMF (tiltedPMF n ν q) aStar) n ≤ 2 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      have hsum : (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) + (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀)
          = 2 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by ring
      linarith
    rw [div_le_iff₀ hsp_pos]
    have h1 := mul_le_mul_of_nonneg_left hlo_k (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ) ^ 10)
    have hcan : 2 * (10 : ℝ) ^ 10 * (1 / (1000 * Real.sqrt (k : ℝ) * σ₀))
        = 2 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]; norm_num
    linarith
  have hkm1_rat : sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar)
      / sumProb n k (tiltedPMF n ν q) n ≤ 4 * (10 : ℝ) ^ 10 := by
    have htail : (3 / 4 : ℝ) ^ (k - 1) ≤ (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀) := by
      rw [le_div_iff₀ (mul_pos hskm1_pos hσ₀_pos)]
      have h1 : (3 / 4 : ℝ) ^ (k - 1) * (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
          = Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀ * (3 / 4 : ℝ) ^ (k - 1) := by ring
      linarith
    have hnum : sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar) ≤ 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      have hsum : 2 * (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
          ≤ 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
        rw [div_le_div_iff₀ (mul_pos hskm1_pos hσ₀_pos) (mul_pos hsk_pos hσ₀_pos)]
        have := mul_le_mul_of_nonneg_right hsk_half hσ₀_pos.le; linarith
      have hsum2 : (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
            + (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀)
          = 2 * (10 : ℝ) ^ 7 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * σ₀) := by ring
      linarith
    rw [div_le_iff₀ hsp_pos]
    have h1 := mul_le_mul_of_nonneg_left hlo_k (by positivity : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 10)
    have hcan : 4 * (10 : ℝ) ^ 10 * (1 / (1000 * Real.sqrt (k : ℝ) * σ₀))
        = 4 * (10 : ℝ) ^ 7 / (Real.sqrt (k : ℝ) * σ₀) := by
      field_simp [ne_of_gt hsk_pos, ne_of_gt hσ₀_pos]; norm_num
    linarith
  have hYall_eq : Y_all_mean = (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k
      * sumProb n k (tiltedPMF n ν q) n := gnpExp_card_coloring_eq_tilted hp_lt1 hν_pos
  have hYall_pos : 0 < Y_all_mean := by
    rw [hYall_eq]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hZ := tiltedZ_pos n hν_pos q
    positivity
  have hzero_le :
      gnpExp n p (fun G => (coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => classCountOfSize σ aStar = 0)) G : ℝ))
        ≤ (c₀ / 4) * Y_all_mean := by
    rw [gnpExp_zeroClassCount_eq_tilted hp_lt1 hν_pos (by linarith : tiltedPMF n ν q aStar < 1), hYall_eq]
    have hpow_exp : (1 - tiltedPMF n ν q aStar) ^ k ≤ c₀ / (8 * (10 : ℝ) ^ 10) := by
      have h1 : (1 - tiltedPMF n ν q aStar) ^ k ≤ Real.exp (-B) := by
        have hstep : 1 - tiltedPMF n ν q aStar ≤ Real.exp (-tiltedPMF n ν q aStar) := by
          linarith [Real.add_one_le_exp (-tiltedPMF n ν q aStar)]
        calc (1 - tiltedPMF n ν q aStar) ^ k
            ≤ (Real.exp (-tiltedPMF n ν q aStar)) ^ k := pow_le_pow_left₀ (by linarith) hstep k
          _ = Real.exp (-(k : ℝ) * tiltedPMF n ν q aStar) := by rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-B) ≤ c₀ / (8 * (10 : ℝ) ^ 10) := by
        calc Real.exp (-B) ≤ Real.exp (-Real.log (8 * (10 : ℝ) ^ 10 / c₀)) := Real.exp_le_exp.mpr (by linarith)
          _ = c₀ / (8 * (10 : ℝ) ^ 10) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      linarith
    have hpre_nn : 0 ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k := by
      have := (tiltedZ_pos n hν_pos q).le; positivity
    have hdel_le : sumProb n k (deleteAtomPMF (tiltedPMF n ν q) aStar) n
        ≤ 2 * (10 : ℝ) ^ 10 * sumProb n k (tiltedPMF n ν q) n := (div_le_iff₀ hsp_pos).mp hdel_rat
    have hdel_nn : 0 ≤ sumProb n k (deleteAtomPMF (tiltedPMF n ν q) aStar) n := by
      unfold sumProb; refine Finset.sum_nonneg fun α _ => Finset.prod_nonneg fun i _ => ?_
      unfold deleteAtomPMF; split_ifs
      · exact le_rfl
      · exact div_nonneg (tiltedPMF_nonneg n hν_pos q _) (by linarith)
    have hprod := mul_le_mul hpow_exp hdel_le hdel_nn (by positivity)
    have hcan : c₀ / (8 * (10 : ℝ) ^ 10) * (2 * (10 : ℝ) ^ 10 * sumProb n k (tiltedPMF n ν q) n)
        = (c₀ / 4) * sumProb n k (tiltedPMF n ν q) n := by ring
    have hmul := mul_le_mul_of_nonneg_left (hcan ▸ hprod) hpre_nn
    dsimp only [q] at hmul ⊢
    linarith
  have hhigh_le :
      gnpExp n p (fun G => (coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ))
        ≤ (c₀ / 4) * Y_all_mean := by
    have haStar_pos : 1 ≤ aStar := by omega
    have hmk := gnpExp_mono hp0 hp1 (markov_high_classCount_le (n := n) (k := k) (M₀ := M₀) haStar_pos)
    have hmul_lhs : gnpExp n p (fun G => (M₀ : ℝ) * (coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ))
        = (M₀ : ℝ) * gnpExp n p (fun G => (coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ)) := by
      unfold gnpExp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun G _ => by ring
    have hsum_rhs : gnpExp n p (fun G => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard aStar,
          (withClassCount (boundedColorings n k n) S G : ℝ))
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard aStar,
            gnpExp n p (fun G => (withClassCount (boundedColorings n k n) S G : ℝ)) := by
      unfold gnpExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hmul_lhs, hsum_rhs,
      gnpExp_sum_withClassCount_eq_tilted hp_lt1 hν_pos (by omega) haStar_pos haStar_le_n haStar_le_n] at hmk
    have hpre_nn : 0 ≤ (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k := by
      have := (tiltedZ_pos n hν_pos q).le; positivity
    have hkm1_le : sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar)
        ≤ 4 * (10 : ℝ) ^ 10 * sumProb n k (tiltedPMF n ν q) n := (div_le_iff₀ hsp_pos).mp hkm1_rat
    have hkm1_nn : 0 ≤ sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar) := by
      unfold sumProb; exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => tiltedPMF_nonneg n hν_pos q _
    have hBexp_nn : 0 ≤ B * Real.exp (2 * Real.sqrt (2 * c) + 2) :=
      le_trans (mul_nonneg (Nat.cast_nonneg k) (tiltedPMF_nonneg n hν_pos q aStar)) hkw_ub
    have hprod := mul_le_mul hkw_ub hkm1_le hkm1_nn hBexp_nn
    have hmul := mul_le_mul_of_nonneg_left hprod hpre_nn
    have hM₀_rpos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_pos
    have hdiv_le : B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10) / (M₀ : ℝ) ≤ c₀ / 4 := by
      rw [div_le_iff₀ hM₀_rpos]
      have h1 := mul_le_mul_of_nonneg_left hM₀_ge (by positivity : (0 : ℝ) ≤ c₀ / 4)
      have hcan : c₀ / 4 * ((16 * (10 : ℝ) ^ 10 / c₀) * B * Real.exp (2 * Real.sqrt (2 * c) + 2))
          = B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10) := by
        field_simp [ne_of_gt hc₀]; ring
      linarith
    have hrew_rhs : (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k
          * ((k : ℝ) * tiltedPMF n ν q aStar * sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar))
        = (k : ℝ) * ((n.factorial : ℝ) / ν ^ n) * (tiltedZ n ν q) ^ k
            * tiltedPMF n ν q aStar * sumProb n (k - 1) (tiltedPMF n ν q) (n - aStar) := by ring
    have hrew_top : (n.factorial : ℝ) / ν ^ n * (tiltedZ n ν q) ^ k
          * (B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10 * sumProb n k (tiltedPMF n ν q) n))
        = (B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10)) * Y_all_mean := by
      rw [hYall_eq]; ring
    have hstep : (M₀ : ℝ) * gnpExp n p (fun G => (coloringSubsetCount
          ((boundedColorings n k n).filter (fun σ => M₀ < classCountOfSize σ aStar)) G : ℝ))
        ≤ (B * Real.exp (2 * Real.sqrt (2 * c) + 2) * (4 * (10 : ℝ) ^ 10)) * Y_all_mean := by
      dsimp only [q] at hrew_rhs hrew_top hmul ⊢
      linarith
    have hdiv := (le_div_iff₀' hM₀_rpos).mpr hstep
    have hstep2 := mul_le_mul_of_nonneg_right hdiv_le hYall_pos.le
    rw [mul_div_right_comm] at hdiv
    linarith
  have hsplit := gnpExp_mono hp0 hp1 (coloringSubsetCount_le_split (a := aStar) (M₀ := M₀) A)
  rw [gnpExp_add, gnpExp_add] at hsplit
  exact ⟨hYall_pos, by linarith⟩

/-- **Theorem 1.3(2) in `G(n, p)` (End-to-End Universal Super-Polynomial Second-Moment Explosion):**
For any fixed `c > 2`, `c₀ > 0`, `ε > 0`, offset `C_off : ℕ`, any `k n = K_all_gnp c n + O(1)`,
and ANY sequence of coloring subsets `A n ⊆ (Fin n → Fin (k n))` retaining
`E[Z_{A n}] ≥ c₀ * E[Z_all]`, eventually:
`exp ((√(c / 2) - 1 - ε) * (n / k n)) ≤ E[Z_{A n}^2] / E[Z_{A n}]^2`,
and in particular `E[Z_{A n}^2] / E[Z_{A n}]^2 → ∞` as `n → ∞`. -/
theorem main_thm_1_3_part2_gnp {c c₀ : ℝ} (hc2 : 2 < c) (hc₀ : 0 < c₀)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      K_all_gnp c n ≤ k n + C_off ∧ k n ≤ K_all_gnp c n + C_off)
    (A : ∀ n : ℕ, Finset (Fin n → Fin (k n)))
    (hretain : ∀ᶠ n : ℕ in Filter.atTop,
      c₀ * Z_all_gnp n (k n) (c / Real.log (n : ℝ))
        ≤ gnpExp n (c / Real.log (n : ℝ))
            (fun G => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let ZA := fun G : SimpleGraph (Fin n) => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)
      Real.exp ((Real.sqrt (c / 2) - 1 - ε) * ((n : ℝ) / (k n : ℝ)))
        ≤ gnpExp n p (fun G => (ZA G) ^ 2) / (gnpExp n p ZA) ^ 2)
    ∧ Tendsto (fun n : ℕ =>
        let p := c / Real.log (n : ℝ)
        let ZA := fun G : SimpleGraph (Fin n) => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)
        gnpExp n p (fun G => (ZA G) ^ 2) / (gnpExp n p ZA) ^ 2) atTop atTop := by
  have hc0 : 0 < c := by linarith
  have hsqc_gt1 : 1 < Real.sqrt (c / 2) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hk_ex : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ k₀ : ℕ, K_all_gnp c n ≤ k₀ ∧ k₀ ≤ K_trunc_gnp c n ∧ k₀ ≤ k n + C_off ∧ k n ≤ k₀ + C_off := by
    filter_upwards [K_thresholds_asymptotics_eventually hc0, hk_near] with n hK hn
    exact ⟨K_all_gnp c n, le_rfl, hK.2.2.2.2.2.1, hn.1, hn.2⟩
  have hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      let p := c / Real.log (n : ℝ)
      let ZA := fun G : SimpleGraph (Fin n) => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)
      Real.exp ((Real.sqrt (c / 2) - 1 - ε) * ((n : ℝ) / (k n : ℝ)))
        ≤ gnpExp n p (fun G => (ZA G) ^ 2) / (gnpExp n p ZA) ^ 2 := by
    intro ε hε
    set ε' := min ε ((Real.sqrt (c / 2) - 1) / 2)
    have hε'0 : 0 < ε' := lt_min hε (by linarith)
    have hε'1 : ε' ≤ Real.sqrt (c / 2) - 1 := le_trans (min_le_right _ _) (by linarith)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    set η := min (1 / 8 : ℝ) (ε' / (8 * Real.sqrt (c / 2)))
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 / 8 := min_le_left _ _
    have hη_ε : 2 * η * Real.sqrt (c / 2) ≤ ε' / 4 := by
      have h1 : η ≤ ε' / (8 * Real.sqrt (c / 2)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (c / 2))
      have hcan : ε' / (8 * Real.sqrt (c / 2)) * (2 * Real.sqrt (c / 2)) = ε' / 4 := by
        field_simp [ne_of_gt (by linarith : 0 < Real.sqrt (c / 2))]; ring
      linarith
    set B := max (1 : ℝ) (Real.log (8 * (10 : ℝ) ^ 10 / c₀) + 1)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB_log : Real.log (8 * (10 : ℝ) ^ 10 / c₀) + 1 ≤ B := le_max_right _ _
    set M₀ := ⌈(16 * (10 : ℝ) ^ 10 / c₀) * B * Real.exp (2 * Real.sqrt (2 * c) + 2)⌉₊ + 1
    have hM₀_pos : 0 < M₀ := Nat.succ_pos _
    have hM₀_ge : (16 * (10 : ℝ) ^ 10 / c₀) * B * Real.exp (2 * Real.sqrt (2 * c) + 2) ≤ (M₀ : ℝ) := by
      have := Nat.le_ceil ((16 * (10 : ℝ) ^ 10 / c₀) * B * Real.exp (2 * Real.sqrt (2 * c) + 2))
      dsimp only [M₀]; push_cast; linarith
    have hlog_top := tendsto_log_nat_atTop
    have hlog2_n := tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1)
    set L_thresh : ℝ :=
      max (max (1000 * c + 1000) (max (100 * (Real.log B + 20) / η) ((200 * c + 400) / η)))
        (max (max ((20 * c + 80) / (ε' / 4)) ((120000 : ℝ) / η ^ 2))
          (max ((200 * (Real.log ((56 / c ^ 2) * B + 10) + 1) / η) + (1200 / η) ^ 2)
            (2 * c * (Real.log (4 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1) / ε' + 100)))
    filter_upwards [offset_k_asymptotics_eventually hc0 hk_ex,
      alphaPlus_asymptotics_eventually hc0,
      hretain,
      Filter.eventually_ge_atTop 1000,
      hlog_top.eventually (Filter.eventually_ge_atTop L_thresh),
      hlog2_n.eventually (Metric.ball_mem_nhds 0
        (by positivity : (0 : ℝ) < min (c / 20) (c / (100 * (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1)))))]
      with n hkn hasym hret hn1000 hlog_big hlog2_sm
    rcases hkn with ⟨hp_pos, hp_half, hq_pos, hq_small, hk_big, hk_le_n, hs_lo, hs_hi,
      hbal, hdiff_lo, _hdiff_hi, hhigh_k, hhigh_km1⟩
    rcases hasym with ⟨_, _, _, h2a_le_n, _, _, _, _, _⟩
    set p := c / Real.log (n : ℝ)
    set q := -Real.log (1 - p)
    set σ₀ := 1 / Real.sqrt q
    set s := (n : ℝ) / (k n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge1 : 1000 * c + 1000 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlog_big)
    have hlog_B : 100 * (Real.log B + 20) / η ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlog_big))
    have hlog_c : (200 * c + 400) / η ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlog_big))
    have hlog_ε : (20 * c + 80) / Real.log (n : ℝ) ≤ ε' / 4 := by
      have h1 : (20 * c + 80) / (ε' / 4) ≤ Real.log (n : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_big))
      exact (div_le_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mpr
        (by have := (div_le_iff₀ (by positivity : 0 < ε' / 4)).mp h1; linarith)
    have hlog_η2 : (120000 : ℝ) / η ^ 2 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_big))
    have hlog_sq_th : 200 * (Real.log ((56 / c ^ 2) * B + 10) + 1) / η + (1200 / η) ^ 2 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_big))
    have hlog_M₀ : 2 * c * (Real.log (4 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1) / ε' + 100 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_big))
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hp1 : p ≤ 1 := by linarith
    have hp_lt1 : p < 1 := by linarith
    have hq1 : q ≤ 1 / 10000 := le_trans hq_small (by norm_num)
    have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
    have hlog_sq : 100 * Real.log ((56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10) ≤ η * Real.log (n : ℝ) := by
      have harg_le : (56 / c ^ 2) * B * (Real.log (n : ℝ)) ^ 3 + 10
          ≤ ((56 / c ^ 2) * B + 10) * (Real.log (n : ℝ)) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith only [h1]
      have hl1 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) (pow_pos hlog_pos 3).ne', Real.log_pow] at hl1
      have hloglog : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
        have h1 : Real.log (Real.sqrt (Real.log (n : ℝ))) ≤ Real.sqrt (Real.log (n : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlog_pos)
        have h2 : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.log_sqrt hlog_pos.le]; ring
        linarith
      have hlogC_nn : 0 ≤ Real.log ((56 / c ^ 2) * B + 10) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (56 / c ^ 2) * B by positivity])
      have hpart1 : 100 * Real.log ((56 / c ^ 2) * B + 10) ≤ (η / 2) * Real.log (n : ℝ) := by
        have h1 : 200 * (Real.log ((56 / c ^ 2) * B + 10) + 1) / η ≤ Real.log (n : ℝ) := by
          have : 0 ≤ (1200 / η) ^ 2 := sq_nonneg _; linarith
        have h2 := (div_le_iff₀ hη0).mp h1
        linarith
      have hpart2 : 600 * Real.sqrt (Real.log (n : ℝ)) ≤ (η / 2) * Real.log (n : ℝ) := by
        have h1 : (1200 / η) ^ 2 ≤ Real.log (n : ℝ) := by
          have : 0 ≤ 200 * (Real.log ((56 / c ^ 2) * B + 10) + 1) / η := by positivity
          linarith
        have hsr := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity)] at hsr
        have hmul := mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg (Real.log (n : ℝ)))
        rw [Real.mul_self_sqrt hlog_pos.le] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul hη0.le
        have hcan : η * (1200 / η * Real.sqrt (Real.log (n : ℝ))) = 1200 * Real.sqrt (Real.log (n : ℝ)) := by
          field_simp [ne_of_gt hη0]
        linarith
      push_cast at hl1
      linarith
    have hlog2_lt : (Real.log (n : ℝ)) ^ 2 / (n : ℝ)
        < min (c / 20) (c / (100 * (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1))) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.rpow_one] at hlog2_sm
      exact hlog2_sm
    have hlog_n : (10 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 2 := by
      have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (c / 20) * (n : ℝ) :=
        (div_le_iff₀ hn_pos).mp (le_trans hlog2_lt.le (min_le_left _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 / c)
      have hcan : 10 / c * (c / 20 * (n : ℝ)) = (n : ℝ) / 2 := by field_simp [ne_of_gt hc0]; ring
      linarith
    have hk_lo : (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) ≤ (k n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hcan : s * (k n : ℝ) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hk_pos.ne'
      have := mul_le_mul_of_nonneg_right hs_hi hk_pos.le
      linarith
    have hk_B : 20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) ≤ (k n : ℝ) := by
      have h1 : (Real.log (n : ℝ)) ^ 2
          ≤ (c / (100 * (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1))) * (n : ℝ) :=
        (div_le_iff₀ hn_pos).mp (le_trans hlog2_lt.le (min_le_right _ _))
      have hden_le : (2.3 / c) * (Real.log (n : ℝ)) ^ 2
          ≤ (n : ℝ) / (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1) := by
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2.3 / c)
        have hcan : 2.3 / c * (c / (100 * (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1)) * (n : ℝ))
            = (2.3 / 100) * ((n : ℝ) / (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1)) := by
          field_simp [ne_of_gt hc0]
        have hpos_rhs : 0 ≤ (n : ℝ) / (20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1) := by positivity
        linarith
      have hstep : 20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1
          ≤ (n : ℝ) / ((2.3 / c) * (Real.log (n : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity : 0 < 20 * B * Real.exp (2 * Real.sqrt (2 * c) + 2) + 1)).mp hden_le
        linarith
      linarith
    -- 1. Build mean-matched saddle point at `M = n` and pick `aStar`!
    obtain ⟨ν, hν_pos, hν_mean, a₀, ha₀_le, hinc, hdec, ha₀_lo, ha₀_hi, _hZ_lo, _hZ_hi,
      hwa₀_lo, hwa₀_hi, hgap_s_a₀⟩ :=
      tilted_saddle_package hc0 hlog_ge1 hp_pos hq_pos hq_small (by omega : alphaPlus c n ≤ n) hs_lo hdiff_lo
    obtain ⟨aStar, haStar_far, haStar_le_n, hwas_le, hB_le_kw, hkw_ub, hu_lb, hu_ub⟩ :=
      exists_lottery_class_size hc2 hB1 hη0 hη1 hn1000 hlog_ge1 hlog_B hlog_c hlog_sq hlog_n
        hp_pos hp_half hq_pos hk_lo hk_le_n hk_B hν_pos ha₀_le hinc hdec ha₀_lo ha₀_hi
        hs_lo hs_hi hwa₀_lo hwa₀_hi hgap_s_a₀
    -- 2. Apply tail-retention helper (`(c₀ / 2) * Y_all_mean ≤ E[Y_{A'}]`)!
    set Y_all_mean := gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin (k n))) : ℝ))
    have hfac_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hEZA_ge : c₀ * Y_all_mean ≤ gnpExp n p (fun G => (coloringSubsetCount (A n) G : ℝ)) := by
      rw [Z_all_gnp_eq_div_factorial, gnpExp_div_const] at hret
      have h1 := mul_le_mul_of_nonneg_right hret hfac_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hfac_pos), div_mul_cancel₀ _ (ne_of_gt hfac_pos)] at h1
      exact h1
    have ⟨hYall_pos, hret_A'⟩ := part2_tail_retention_helper hc₀ hp_pos.le hp_lt1 hq_pos hq1
      hk_big hν_pos hM₀_pos hν_mean ha₀_le haStar_far haStar_le_n hinc hdec ha₀_lo ha₀_hi
      hhigh_k hhigh_km1 hwas_le hB_log hB_le_kw hkw_ub hM₀_ge (A n) hEZA_ge
    have hEZA_pos : 0 < gnpExp n p (fun G => (coloringSubsetCount (A n) G : ℝ)) :=
      lt_of_lt_of_le (mul_pos hc₀ hYall_pos) hEZA_ge
    have hEZA_le : gnpExp n p (fun G => (coloringSubsetCount (A n) G : ℝ)) ≤ Y_all_mean := by
      refine gnpExp_mono hp_pos.le hp1 fun G => ?_
      rw [coloringSubsetCount_eq_sum_indicator, card_coloring_eq_sum_proper]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
    have hEI_pos : 0 < (n.choose aStar : ℝ) * (1 - p) ^ (aStar.choose 2) :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos haStar_le_n)) (pow_pos (by linarith) _)
    have hexpl := gnp_universal_coloring_second_moment_explosion hp_pos.le hp1 hM₀_pos hc₀.le
      (A n) hEZA_pos hEZA_le hEI_pos hret_A'
    -- Scale-invariance of `E[(Y / k!)^2] / E[Y / k!]^2 = E[Y^2] / E[Y]^2`!
    have hscale_sm :
        gnpExp n p (fun G => ((coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)) ^ 2)
            / (gnpExp n p (fun G => (coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ))) ^ 2
          = gnpExp n p (fun G => (coloringSubsetCount (A n) G : ℝ) ^ 2)
              / (gnpExp n p (fun G => (coloringSubsetCount (A n) G : ℝ))) ^ 2 := by
      have hnum : gnpExp n p (fun G => ((coloringSubsetCount (A n) G : ℝ) / ((k n).factorial : ℝ)) ^ 2)
          = gnpExp n p (fun G => (coloringSubsetCount (A n) G : ℝ) ^ 2) / ((k n).factorial : ℝ) ^ 2 := by
        simp_rw [div_pow]; exact gnpExp_div_const p _ _
      rw [hnum, gnpExp_div_const, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 (ne_of_gt hfac_pos))]
    dsimp only
    rw [hscale_sm]
    refine le_trans ?_ hexpl
    -- 5. Plug in `indepSetCount_lottery_exp_le`!
    have hEI_ub := indepSetCount_lottery_exp_le hc2 hε'0 hε'1 hη0 hη_ε (by omega) (by omega)
      hlog_ge1 hlog_ε hlog_η2 hp_pos hp_half hbal hgap_s_a₀ hu_lb haStar_le_n
    have hconst_le : Real.exp (-(ε' / 2) * s) ≤ c₀ ^ 2 / (4 * (M₀ : ℝ) ^ 2) := by
      have h1 : Real.log (4 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) ≤ (ε' / 2) * s := by
        have hstep : 2 * c * (Real.log (4 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1) / ε' ≤ Real.log (n : ℝ) := by linarith
        have hmul := (div_le_iff₀ hε'0).mp hstep
        have hs_ge : (Real.log (n : ℝ)) ^ 2 / c ≤ s := by
          have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / c := by positivity
          have hrew : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 = 1.3 * ((Real.log (n : ℝ)) ^ 2 / c) := by ring
          linarith
        have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
        have hlog_le_sq : Real.log (n : ℝ) / c ≤ s := by
          have h1' : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog1]
          exact le_trans (div_le_div_of_nonneg_right h1' hc0.le) hs_ge
        have hmul2 := mul_le_mul_of_nonneg_left hlog_le_sq (by positivity : (0 : ℝ) ≤ ε' / 2)
        have hmul3 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 1 / (2 * c))
        have hcan : 2 * c * (Real.log (4 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1) * (1 / (2 * c))
            = Real.log (4 * (M₀ : ℝ) ^ 2 / c₀ ^ 2) + 1 := by field_simp [ne_of_gt hc0]
        have hcan2 : Real.log (n : ℝ) * ε' * (1 / (2 * c)) = ε' / 2 * (Real.log (n : ℝ) / c) := by ring
        linarith
      calc Real.exp (-(ε' / 2) * s)
          ≤ Real.exp (-Real.log (4 * (M₀ : ℝ) ^ 2 / c₀ ^ 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = c₀ ^ 2 / (4 * (M₀ : ℝ) ^ 2) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc Real.exp ((Real.sqrt (c / 2) - 1 - ε) * s)
        ≤ Real.exp ((Real.sqrt (c / 2) - 1 - ε') * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = Real.exp (-(ε' / 2) * s) / Real.exp (-(Real.sqrt (c / 2) - 1 - ε' / 2) * s) := by
          rw [← Real.exp_sub]; congr 1; ring
      _ ≤ (c₀ ^ 2 / (4 * (M₀ : ℝ) ^ 2)) / ((n.choose aStar : ℝ) * (1 - p) ^ (aStar.choose 2)) :=
          div_le_div₀ (by positivity) hconst_le hEI_pos hEI_ub
      _ = c₀ ^ 2 / (4 * (M₀ : ℝ) ^ 2 * ((n.choose aStar : ℝ) * (1 - p) ^ (aStar.choose 2))) := by
          rw [div_div]
  refine ⟨hmain, ?_⟩
  set δ₀ := (Real.sqrt (c / 2) - 1) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hexp_top : Tendsto (fun n : ℕ => Real.exp (δ₀ * ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))) atTop atTop := by
    have hlog2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_nat_atTop
    have hmul : Tendsto (fun n : ℕ => (δ₀ * (1.3 / c)) * (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hlog2
    have hrew : (fun n : ℕ => Real.exp (δ₀ * ((1.3 / c) * (Real.log (n : ℝ)) ^ 2)))
        = fun n : ℕ => Real.exp ((δ₀ * (1.3 / c)) * (Real.log (n : ℝ)) ^ 2) := by
      funext n; congr 1; ring
    rw [hrew]
    exact Real.tendsto_exp_atTop.comp hmul
  refine tendsto_atTop_mono' atTop ?_ hexp_top
  filter_upwards [hmain δ₀ hδ₀_pos, offset_k_asymptotics_eventually hc0 hk_ex] with n hm hkn
  have hs_lo : (1.3 : ℝ) / c * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k n : ℝ) := hkn.2.2.2.2.2.2.1
  have hrew : Real.sqrt (c / 2) - 1 - δ₀ = δ₀ := by dsimp only [δ₀]; ring
  have hstep : Real.exp (δ₀ * ((1.3 / c) * (Real.log (n : ℝ)) ^ 2))
      ≤ Real.exp ((Real.sqrt (c / 2) - 1 - δ₀) * ((n : ℝ) / (k n : ℝ))) :=
    Real.exp_le_exp.mpr (by rw [hrew]; exact mul_le_mul_of_nonneg_left hs_lo hδ₀_pos.le)
  exact le_trans hstep hm

end ChiGnpE2E
