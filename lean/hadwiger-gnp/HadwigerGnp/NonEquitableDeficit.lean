module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-!
# Pillar 3: Non-Equitable Deficit Identity, Case II Pigeonhole, and Pair-Overlap Gap

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

First-principles Lean 4.37.0 formalization of Section 4 (eqs. (4.1)–(4.2) and Case I/II
pigeonhole bounds) and Section 5 Lemma 5.2 (deterministic pair-overlap gap) from
*Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number of Dense
Random Graphs*:

- Spanning equitable parameters `s₀ = ⌊n/t⌋`, `s₁ = s₀ + 1`, `m₀ = t s₁ - n`, `m₁ = n - t s₀`.
- Exact non-equitable deficit identity (eq. (4.1)): `k_{s₀} + D_- = m₀ + D_+`, proved both
  for general size-frequency vectors `k : ℕ → ℕ` and directly for branch-set size partitions
  `sizes : Fin t → ℕ`.
- Case II deterministic lower bound (eq. (4.2)): `k_{s₁} ≥ m₁ - 2 D_+` and its pigeonhole
  consequence `D_+ < m₁ / 3 → k_{s₁} ≥ m₁ / 3`.
- Case I small-block pigeonhole bound `2 k_{s₀} < m₀ + D_+ → 2 D_- > m₀ + D_+` and
  `D_- ≤ s₀ ∑_{r < s₀} k_r`.
- Lemma 5.2 (all three parts): for any contingency table `C` with row and column sums `≤ s₀`
  (`s₀ ≥ 3`) and any non-identical pair `(e, f)` (`d(e, f) < s₀^2`),
  (1) `d(e, f) ≤ s₀^2 - s₀` (and `≤ (s₀ - 1)^2 + 1` when all four entries are `≤ s₀ - 1`);
  (2) `d(e, f) > s₀ → max(c_{ij}, c_{ij'}) ≥ 2 ∧ max(c_{i'j}, c_{i'j'}) ≥ 2`;
  (3) if a diagonal pair has both entries `≥ 2` and no such diagonal pair contains an entry
      in `[3, s₀ - 1]`, then `d(e, f) ≤ 2 s₀` and at least one entry equals `2`.
-/

@[expose] public section

namespace HadwigerGnp

open Finset

/-! ### Part A: Spanning Equitable Parameters & Non-Equitable Deficit Identity (Section 4) -/

/-- Lower equitable branch-set size `s₀ = ⌊n / t⌋`. -/
def eqS0 (n t : ℕ) : ℕ := n / t

/-- Upper equitable branch-set size `s₁ = ⌊n / t⌋ + 1`. -/
def eqS1 (n t : ℕ) : ℕ := n / t + 1

/-- Number of `s₀`-sets in the unique spanning equitable partition: `m₀ = t (s₀ + 1) - n`. -/
def eqM0 (n t : ℕ) : ℕ := t * (n / t + 1) - n

/-- Number of `s₁`-sets in the unique spanning equitable partition: `m₁ = n - t s₀`. -/
def eqM1 (n t : ℕ) : ℕ := n - t * (n / t)

/-- Small-set deficit `D_- = ∑_{r=1}^{s₀-1} (s₀ + 1 - r) k_r`. -/
def deficitMinus (s₀ : ℕ) (k : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico 1 s₀, (s₀ + 1 - r) * k r

/-- Large-set + unused-vertex surplus `D_+ = n₀ + ∑_{r=s₁+1}^{N} (r - s₁) k_r`. -/
def deficitPlus (s₁ N n₀ : ℕ) (k : ℕ → ℕ) : ℕ :=
  n₀ + ∑ r ∈ Finset.Icc (s₁ + 1) N, (r - s₁) * k r

/-- Size-frequency count `k_r = #{i : Fin t | sizes i = r}` for a branch-set partition. -/
def sizeCount {t : ℕ} (sizes : Fin t → ℕ) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin t => sizes i = r)).card

/-- Basic identities of the spanning equitable parameters `(s₀, s₁, m₀, m₁)`. -/
theorem equitable_params_spec {n t : ℕ} (ht : 1 ≤ t) :
    1 ≤ eqM0 n t ∧
    eqM0 n t + eqM1 n t = t ∧
    eqM0 n t * eqS0 n t + eqM1 n t * eqS1 n t = n := by
  unfold eqM0 eqM1 eqS0 eqS1
  have hmod : n % t < t := Nat.mod_lt n (by omega)
  have hdiv : t * (n / t) + n % t = n := Nat.div_add_mod n t
  have hmul : t * (n / t + 1) = t * (n / t) + t := by ring
  have hm0 : t * (n / t + 1) - n = t - n % t := by omega
  have hm1 : n - t * (n / t) = n % t := by omega
  refine ⟨by omega, by omega, ?_⟩
  rw [hm0, hm1]
  have hle : n % t ≤ t := le_of_lt hmod
  zify [hle]
  have hdiv_z : (t : ℤ) * (n / t : ℤ) + (n % t : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
  linarith

private lemma sum_Icc_split_s0_s1 {s₀ N : ℕ} (hs₀ : 1 ≤ s₀) (hN : s₀ + 1 ≤ N) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.Icc 1 N, f r =
      (∑ r ∈ Finset.Ico 1 s₀, f r) + f s₀ + f (s₀ + 1) +
      (∑ r ∈ Finset.Icc (s₀ + 2) N, f r) := by
  have h1 : Finset.Icc 1 N = Finset.Icc 1 (s₀ + 1) ∪ Finset.Icc (s₀ + 2) N := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 (s₀ + 1)) (Finset.Icc (s₀ + 2) N) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_Icc] at hr1 hr2; omega
  have h2 : Finset.Icc 1 (s₀ + 1) = insert (s₀ + 1) (Finset.Icc 1 s₀) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h3 : Finset.Icc 1 s₀ = insert s₀ (Finset.Ico 1 s₀) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_insert (by simp), h3,
      Finset.sum_insert (by simp)]
  omega

/-- Exact non-equitable deficit identity (eq. (4.1)):
for any `n, t ≥ 1` with `t ≤ n`, `s₀ = ⌊n/t⌋`, `s₁ = s₀ + 1`, `N ≥ s₁`, and any size-count
profile `k : ℕ → ℕ` with `∑_{r=1}^N k_r = t` and `n₀ + ∑_{r=1}^N r k_r = n`,
`k_{s₀} + D_- = m₀ + D_+`. -/
theorem nonEquitable_deficit_identity {n t N n₀ : ℕ} (ht : 1 ≤ t) (hnt : t ≤ n)
    (hN : eqS1 n t ≤ N) (k : ℕ → ℕ)
    (hsum_k : ∑ r ∈ Finset.Icc 1 N, k r = t)
    (hsum_rk : n₀ + ∑ r ∈ Finset.Icc 1 N, r * k r = n) :
    k (eqS0 n t) + deficitMinus (eqS0 n t) k =
      eqM0 n t + deficitPlus (eqS1 n t) N n₀ k := by
  set s₀ := eqS0 n t
  set s₁ := eqS1 n t
  have hs₀ : 1 ≤ s₀ := Nat.div_pos hnt (by omega)
  have h1 := sum_Icc_split_s0_s1 hs₀ hN k
  have h2 := sum_Icc_split_s0_s1 hs₀ hN (fun r => r * k r)
  have hm0_add : eqM0 n t + n = t * s₁ := by
    unfold eqM0
    have hmod : n % t < t := Nat.mod_lt n (by omega)
    have hdiv : t * (n / t) + n % t = n := Nat.div_add_mod n t
    change t * s₁ - n + n = t * s₁
    have : n ≤ t * s₁ := by
      have : s₁ = n / t + 1 := rfl
      nlinarith
    omega
  -- Compute in ℤ to handle (s₁ - r) and (r - s₁) cleanly
  have hsmall_z : ((deficitMinus s₀ k : ℕ) : ℤ) =
      ∑ r ∈ Finset.Ico 1 s₀, ((s₁ : ℤ) - (r : ℤ)) * (k r : ℤ) := by
    unfold deficitMinus
    push_cast
    apply Finset.sum_congr rfl
    intro r hr
    have hle : r ≤ s₀ + 1 := by simp only [Finset.mem_Ico] at hr; omega
    have hs1_eq : (s₁ : ℤ) = (s₀ : ℤ) + 1 := by exact_mod_cast (rfl : s₁ = s₀ + 1)
    rw [Nat.cast_sub hle, hs1_eq]
    push_cast
    rfl
  have hlarge_z : ((deficitPlus s₁ N n₀ k : ℕ) : ℤ) =
      (n₀ : ℤ) + ∑ r ∈ Finset.Icc (s₁ + 1) N, ((r : ℤ) - (s₁ : ℤ)) * (k r : ℤ) := by
    unfold deficitPlus
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    have hle : s₁ ≤ r := by simp only [Finset.mem_Icc] at hr; omega
    rw [Nat.cast_sub hle]
  have hs1_def : s₁ = s₀ + 1 := rfl
  have hs1_sum : (s₁ : ℤ) * (t : ℤ) =
      (∑ r ∈ Finset.Ico 1 s₀, (s₁ : ℤ) * (k r : ℤ)) +
      (s₁ : ℤ) * (k s₀ : ℤ) + (s₁ : ℤ) * (k s₁ : ℤ) +
      (∑ r ∈ Finset.Icc (s₁ + 1) N, (s₁ : ℤ) * (k r : ℤ)) := by
    have h1z : (t : ℤ) =
        (∑ r ∈ Finset.Ico 1 s₀, (k r : ℤ)) + (k s₀ : ℤ) + (k s₁ : ℤ) +
        (∑ r ∈ Finset.Icc (s₁ + 1) N, (k r : ℤ)) := by
      have : ∑ r ∈ Finset.Icc 1 N, k r =
          (∑ r ∈ Finset.Ico 1 s₀, k r) + k s₀ + k s₁ + ∑ r ∈ Finset.Icc (s₁ + 1) N, k r := by
        simpa only [hs1_def] using h1
      rw [hsum_k] at this
      exact_mod_cast this
    rw [h1z]
    rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hrk_sum : (n : ℤ) = (n₀ : ℤ) +
      (∑ r ∈ Finset.Ico 1 s₀, (r : ℤ) * (k r : ℤ)) +
      (s₀ : ℤ) * (k s₀ : ℤ) + (s₁ : ℤ) * (k s₁ : ℤ) +
      (∑ r ∈ Finset.Icc (s₁ + 1) N, (r : ℤ) * (k r : ℤ)) := by
    have h2z : (n₀ : ℤ) + ((∑ r ∈ Finset.Ico 1 s₀, (r : ℤ) * (k r : ℤ)) +
        (s₀ : ℤ) * (k s₀ : ℤ) + (s₁ : ℤ) * (k s₁ : ℤ) +
        (∑ r ∈ Finset.Icc (s₁ + 1) N, (r : ℤ) * (k r : ℤ))) = (n : ℤ) := by
      have h2' : ∑ r ∈ Finset.Icc 1 N, r * k r =
          (∑ r ∈ Finset.Ico 1 s₀, r * k r) + s₀ * k s₀ + s₁ * k s₁ +
          ∑ r ∈ Finset.Icc (s₁ + 1) N, r * k r := by
        simpa only [hs1_def] using h2
      have : n₀ + ((∑ r ∈ Finset.Ico 1 s₀, r * k r) + s₀ * k s₀ + s₁ * k s₁ +
          ∑ r ∈ Finset.Icc (s₁ + 1) N, r * k r) = n := by rw [← h2']; exact hsum_rk
      exact_mod_cast this
    linarith
  have hm0_z : (eqM0 n t : ℤ) + (n : ℤ) = (t : ℤ) * (s₁ : ℤ) := by exact_mod_cast hm0_add
  have hsub_small :
      (∑ r ∈ Finset.Ico 1 s₀, (s₁ : ℤ) * (k r : ℤ)) -
      (∑ r ∈ Finset.Ico 1 s₀, (r : ℤ) * (k r : ℤ)) =
      ∑ r ∈ Finset.Ico 1 s₀, ((s₁ : ℤ) - (r : ℤ)) * (k r : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  have hsub_large :
      (∑ r ∈ Finset.Icc (s₁ + 1) N, (r : ℤ) * (k r : ℤ)) -
      (∑ r ∈ Finset.Icc (s₁ + 1) N, (s₁ : ℤ) * (k r : ℤ)) =
      ∑ r ∈ Finset.Icc (s₁ + 1) N, ((r : ℤ) - (s₁ : ℤ)) * (k r : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  have hs1_eq : (s₁ : ℤ) = (s₀ : ℤ) + 1 := by exact_mod_cast hs1_def
  have hks0_diff : (s₁ : ℤ) * (k s₀ : ℤ) - (s₀ : ℤ) * (k s₀ : ℤ) = (k s₀ : ℤ) := by
    rw [hs1_eq]; ring
  zify
  rw [hsmall_z, hlarge_z]
  linarith

/-- Exact non-equitable deficit identity directly on any branch-set size partition
`sizes : Fin t → ℕ` of at most `n` vertices into `t` non-empty classes (`1 ≤ sizes i`). -/
theorem nonEquitable_deficit_identity_partition {n t : ℕ} (ht : 1 ≤ t) (hnt : t ≤ n)
    (sizes : Fin t → ℕ) (hpos : ∀ i, 1 ≤ sizes i) (hle : ∑ i : Fin t, sizes i ≤ n) :
    sizeCount sizes (eqS0 n t) + deficitMinus (eqS0 n t) (sizeCount sizes) =
      eqM0 n t + deficitPlus (eqS1 n t) (max n (eqS1 n t)) (n - ∑ i : Fin t, sizes i) (sizeCount sizes) := by
  set N := max n (eqS1 n t)
  have hN : eqS1 n t ≤ N := le_max_right n (eqS1 n t)
  have hsizes_le : ∀ i : Fin t, sizes i ∈ Finset.Icc 1 N := by
    intro i
    refine Finset.mem_Icc.mpr ⟨hpos i, le_trans ?_ (le_max_left n (eqS1 n t))⟩
    calc sizes i ≤ ∑ j : Fin t, sizes j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ n := hle
  have hsum_k : ∑ r ∈ Finset.Icc 1 N, sizeCount sizes r = t := by
    unfold sizeCount
    have hcard := Finset.card_biUnion (s := Finset.Icc 1 N)
      (t := fun r => Finset.univ.filter (fun i : Fin t => sizes i = r)) (by
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        simp only [Finset.mem_filter] at hi₁ hi₂
        exact hne (hi₁.2.symm.trans hi₂.2))
    rw [← hcard]
    have hun : (Finset.Icc 1 N).biUnion (fun r => Finset.univ.filter (fun i : Fin t => sizes i = r)) =
        Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨sizes i, hsizes_le i, rfl⟩
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have hsum_rk : (n - ∑ i : Fin t, sizes i) + ∑ r ∈ Finset.Icc 1 N, r * sizeCount sizes r = n := by
    have hfib : ∑ r ∈ Finset.Icc 1 N, r * sizeCount sizes r = ∑ i : Fin t, sizes i := by
      calc
        ∑ r ∈ Finset.Icc 1 N, r * sizeCount sizes r
            = ∑ r ∈ Finset.Icc 1 N, ∑ i ∈ Finset.univ.filter (fun i : Fin t => sizes i = r), sizes i := by
              apply Finset.sum_congr rfl
              intro r _
              unfold sizeCount
              rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
                  Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ i : Fin t, sizes i := by
              have hsu := Finset.sum_biUnion (s := Finset.Icc 1 N)
                (t := fun r => Finset.univ.filter (fun i : Fin t => sizes i = r))
                (f := sizes) (by
                  intro r₁ _ r₂ _ hne
                  dsimp only [Function.onFun]
                  rw [Finset.disjoint_left]
                  intro i hi₁ hi₂
                  simp only [Finset.mem_filter] at hi₁ hi₂
                  exact hne (hi₁.2.symm.trans hi₂.2))
              rw [← hsu]
              have hun : (Finset.Icc 1 N).biUnion (fun r => Finset.univ.filter (fun i : Fin t => sizes i = r)) =
                  Finset.univ := by
                ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                exact ⟨sizes i, hsizes_le i, rfl⟩
              rw [hun]
    rw [hfib]
    omega
  exact nonEquitable_deficit_identity ht hnt hN (sizeCount sizes) hsum_k hsum_rk

/-- `D_- ≥ 2 ∑_{r < s₀} k_r` because every `r ≤ s₀ - 1` has weight `s₀ + 1 - r ≥ 2`. -/
theorem deficitMinus_ge_two_mul_small (s₀ : ℕ) (k : ℕ → ℕ) :
    2 * ∑ r ∈ Finset.Ico 1 s₀, k r ≤ deficitMinus s₀ k := by
  unfold deficitMinus
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hlt : r < s₀ := (Finset.mem_Ico.mp hr).2
  exact Nat.mul_le_mul_right (k r) (by omega)

/-- `D_+ ≥ ∑_{r > s₁} k_r` because every `r ≥ s₁ + 1` has weight `r - s₁ ≥ 1`. -/
theorem deficitPlus_ge_large (s₁ N n₀ : ℕ) (k : ℕ → ℕ) :
    ∑ r ∈ Finset.Icc (s₁ + 1) N, k r ≤ deficitPlus s₁ N n₀ k := by
  unfold deficitPlus
  calc
    ∑ r ∈ Finset.Icc (s₁ + 1) N, k r
        = ∑ r ∈ Finset.Icc (s₁ + 1) N, 1 * k r := by simp
    _ ≤ ∑ r ∈ Finset.Icc (s₁ + 1) N, (r - s₁) * k r := by
          apply Finset.sum_le_sum
          intro r hr
          have hge : s₁ + 1 ≤ r := (Finset.mem_Icc.mp hr).1
          exact Nat.mul_le_mul_right (k r) (by omega)
    _ ≤ n₀ + ∑ r ∈ Finset.Icc (s₁ + 1) N, (r - s₁) * k r := Nat.le_add_left _ _

/-- Case II deterministic lower bound (eq. (4.2)): `k_{s₁} ≥ m₁ - 2 D_+`
(stated cleanly in `ℕ` as `m₁ ≤ k_{s₁} + 2 D_+`). -/
theorem caseII_ks1_lower_bound {n t N n₀ : ℕ} (ht : 1 ≤ t) (hnt : t ≤ n)
    (hN : eqS1 n t ≤ N) (k : ℕ → ℕ)
    (hsum_k : ∑ r ∈ Finset.Icc 1 N, k r = t)
    (hsum_rk : n₀ + ∑ r ∈ Finset.Icc 1 N, r * k r = n) :
    eqM1 n t ≤ k (eqS1 n t) + 2 * deficitPlus (eqS1 n t) N n₀ k := by
  set s₀ := eqS0 n t
  set s₁ := eqS1 n t
  have hs₀ : 1 ≤ s₀ := Nat.div_pos hnt (by omega)
  have hdef := nonEquitable_deficit_identity ht hnt hN k hsum_k hsum_rk
  have hdm := deficitMinus_ge_two_mul_small s₀ k
  have hdp := deficitPlus_ge_large s₁ N n₀ k
  have hm := (equitable_params_spec (n := n) ht).2.1
  have hs1_def : s₁ = s₀ + 1 := rfl
  have hsplit := sum_Icc_split_s0_s1 hs₀ hN k
  rw [hsum_k] at hsplit
  have hsplit' : t = (∑ r ∈ Finset.Ico 1 s₀, k r) + k s₀ + k s₁ + ∑ r ∈ Finset.Icc (s₁ + 1) N, k r := by
    simpa only [hs1_def] using hsplit
  change k s₀ + deficitMinus s₀ k = eqM0 n t + deficitPlus s₁ N n₀ k at hdef
  change eqM1 n t ≤ k s₁ + 2 * deficitPlus s₁ N n₀ k
  omega

/-- Case II pigeonhole corollary: if `D_+ < m₁ / 3` (`3 * D_+ < m₁`), then
`k_{s₁} ≥ m₁ / 3` (`m₁ ≤ 3 * k_{s₁}`). -/
theorem caseII_pigeonhole_third {n t N n₀ : ℕ} (ht : 1 ≤ t) (hnt : t ≤ n)
    (hN : eqS1 n t ≤ N) (k : ℕ → ℕ)
    (hsum_k : ∑ r ∈ Finset.Icc 1 N, k r = t)
    (hsum_rk : n₀ + ∑ r ∈ Finset.Icc 1 N, r * k r = n)
    (hD : 3 * deficitPlus (eqS1 n t) N n₀ k < eqM1 n t) :
    eqM1 n t ≤ 3 * k (eqS1 n t) := by
  have hlb := caseII_ks1_lower_bound ht hnt hN k hsum_k hsum_rk
  omega

/-- Case I small-block pigeonhole bound (Section 4): if `2 * k_{s₀} < m₀ + D_+`, then
`m₀ + D_+ < 2 * D_-` and `D_- ≤ s₀ * ∑_{r < s₀} k_r`. -/
theorem caseI_small_block_pigeonhole {n t N n₀ : ℕ} (ht : 1 ≤ t) (hnt : t ≤ n)
    (hN : eqS1 n t ≤ N) (k : ℕ → ℕ)
    (hsum_k : ∑ r ∈ Finset.Icc 1 N, k r = t)
    (hsum_rk : n₀ + ∑ r ∈ Finset.Icc 1 N, r * k r = n)
    (hks0 : 2 * k (eqS0 n t) < eqM0 n t + deficitPlus (eqS1 n t) N n₀ k) :
    eqM0 n t + deficitPlus (eqS1 n t) N n₀ k < 2 * deficitMinus (eqS0 n t) k ∧
    deficitMinus (eqS0 n t) k ≤ eqS0 n t * ∑ r ∈ Finset.Ico 1 (eqS0 n t), k r := by
  have hdef := nonEquitable_deficit_identity ht hnt hN k hsum_k hsum_rk
  refine ⟨by omega, ?_⟩
  unfold deficitMinus
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  exact Nat.mul_le_mul_right (k r) (by omega)

/-! ### Part B: Lemma 5.2 — Deterministic Pair-Overlap Gap `d(e, f) ≤ s₀^2 - s₀` -/

/-- Edge overlap `d(e, f) = c_{ij} c_{i'j'} + c_{ij'} c_{i'j}` for a 2×2 contingency submatrix. -/
def pairOverlap (x₁ x₂ y₁ y₂ : ℕ) : ℕ :=
  x₁ * y₂ + x₂ * y₁

/-- Always `d(e, f) ≤ s₀^2` under row/column sum bounds `≤ s₀`. -/
theorem pairOverlap_le_sq {s₀ x₁ x₂ y₁ y₂ : ℕ}
    (hr1 : x₁ + x₂ ≤ s₀) (hr2 : y₁ + y₂ ≤ s₀) :
    pairOverlap x₁ x₂ y₁ y₂ ≤ s₀ ^ 2 := by
  unfold pairOverlap
  nlinarith

/-- Lemma 5.2(1) strict interior refinement: if all four entries are `≤ s₀ - 1`, then
`d(e, f) ≤ (s₀ - 1)^2 + 1` (which is strictly less than `s₀^2 - s₀` for `s₀ ≥ 3`). -/
theorem pairOverlap_interior_gap {s₀ x₁ x₂ y₁ y₂ : ℕ} (hs₀ : 3 ≤ s₀)
    (hr1 : x₁ + x₂ ≤ s₀) (hr2 : y₁ + y₂ ≤ s₀)
    (hx1 : x₁ ≤ s₀ - 1) (hx2 : x₂ ≤ s₀ - 1) (hy1 : y₁ ≤ s₀ - 1) (hy2 : y₂ ≤ s₀ - 1) :
    pairOverlap x₁ x₂ y₁ y₂ ≤ (s₀ - 1) ^ 2 + 1 ∧
    pairOverlap x₁ x₂ y₁ y₂ < s₀ ^ 2 - s₀ := by
  unfold pairOverlap
  -- By symmetry, check whether y₂ ≥ y₁ or y₁ ≥ y₂; maximize linear function in (x₁, x₂)
  have h1 : x₁ * y₂ + x₂ * y₁ ≤ (s₀ - 1) ^ 2 + 1 := by
    have h1_z : (x₁ : ℤ) * y₂ + x₂ * y₁ ≤ ((s₀ : ℤ) - 1) ^ 2 + 1 := by
      have hr1z : (x₁ : ℤ) + x₂ ≤ s₀ := by exact_mod_cast hr1
      have hr2z : (y₁ : ℤ) + y₂ ≤ s₀ := by exact_mod_cast hr2
      have hx1z : (x₁ : ℤ) ≤ s₀ - 1 := by omega
      have hx2z : (x₂ : ℤ) ≤ s₀ - 1 := by omega
      have hy1z : (y₁ : ℤ) ≤ s₀ - 1 := by omega
      have hy2z : (y₂ : ℤ) ≤ s₀ - 1 := by omega
      have hs0z : (3 : ℤ) ≤ s₀ := by exact_mod_cast hs₀
      by_cases hcmp : (y₁ : ℤ) ≤ y₂
      · nlinarith
      · push Not at hcmp
        nlinarith
    have hle1 : 1 ≤ s₀ := by omega
    zify [hle1]
    exact h1_z
  refine ⟨h1, ?_⟩
  have hlt : (s₀ - 1) ^ 2 + 1 < s₀ ^ 2 - s₀ := by
    have hle1 : 1 ≤ s₀ := by omega
    have hle2 : s₀ ≤ s₀ ^ 2 := by nlinarith
    zify [hle1, hle2]
    have hs0z : (3 : ℤ) ≤ s₀ := by exact_mod_cast hs₀
    nlinarith
  omega

/-- Lemma 5.2(1): Deterministic pair-overlap gap `d(e, f) ≤ s₀^2 - s₀` for every
non-identical pair (`d(e, f) < s₀^2`) in any contingency table with `s₀ ≥ 3`. -/
theorem pairOverlap_gap_le {s₀ x₁ x₂ y₁ y₂ : ℕ} (hs₀ : 3 ≤ s₀)
    (hr1 : x₁ + x₂ ≤ s₀) (hr2 : y₁ + y₂ ≤ s₀)
    (hc1 : x₁ + y₁ ≤ s₀) (hc2 : x₂ + y₂ ≤ s₀)
    (hlt : pairOverlap x₁ x₂ y₁ y₂ < s₀ ^ 2) :
    pairOverlap x₁ x₂ y₁ y₂ ≤ s₀ ^ 2 - s₀ := by
  by_cases hmax : x₁ = s₀ ∨ x₂ = s₀ ∨ y₁ = s₀ ∨ y₂ = s₀
  · unfold pairOverlap at hlt ⊢
    have hle : s₀ ≤ s₀ ^ 2 := by nlinarith
    rcases hmax with hx1 | hx2 | hy1 | hy2
    · have hx2 : x₂ = 0 := by omega
      have hy1 : y₁ = 0 := by omega
      have hy2 : y₂ ≤ s₀ - 1 := by
        by_contra h; push Not at h
        have : s₀ ≤ y₂ := by omega
        rw [hx1, hx2, hy1] at hlt; nlinarith
      rw [hx1, hx2, hy1]
      have hle1 : 1 ≤ s₀ := by omega
      zify [hle1, hle] at hy2 ⊢; nlinarith
    · have hx1 : x₁ = 0 := by omega
      have hy2 : y₂ = 0 := by omega
      have hy1 : y₁ ≤ s₀ - 1 := by
        by_contra h; push Not at h
        have : s₀ ≤ y₁ := by omega
        rw [hx1, hx2, hy2] at hlt; nlinarith
      rw [hx1, hx2, hy2]
      have hle1 : 1 ≤ s₀ := by omega
      zify [hle1, hle] at hy1 ⊢; nlinarith
    · have hx1 : x₁ = 0 := by omega
      have hy2 : y₂ = 0 := by omega
      have hx2 : x₂ ≤ s₀ - 1 := by
        by_contra h; push Not at h
        have : s₀ ≤ x₂ := by omega
        rw [hx1, hy1, hy2] at hlt; nlinarith
      rw [hx1, hy1, hy2]
      have hle1 : 1 ≤ s₀ := by omega
      zify [hle1, hle] at hx2 ⊢; nlinarith
    · have hx2 : x₂ = 0 := by omega
      have hy1 : y₁ = 0 := by omega
      have hx1 : x₁ ≤ s₀ - 1 := by
        by_contra h; push Not at h
        have : s₀ ≤ x₁ := by omega
        rw [hx2, hy1, hy2] at hlt; nlinarith
      rw [hx2, hy1, hy2]
      have hle1 : 1 ≤ s₀ := by omega
      zify [hle1, hle] at hx1 ⊢; nlinarith
  · push Not at hmax
    have hx1 : x₁ ≤ s₀ - 1 := by omega
    have hx2 : x₂ ≤ s₀ - 1 := by omega
    have hy1 : y₁ ≤ s₀ - 1 := by omega
    have hy2 : y₂ ≤ s₀ - 1 := by omega
    exact le_of_lt (pairOverlap_interior_gap hs₀ hr1 hr2 hx1 hx2 hy1 hy2).2

/-- Lemma 5.2(2): If `d(e, f) > s₀`, then each row contains an entry `≥ 2`
(at least two entries in distinct rows are `≥ 2`). -/
theorem pairOverlap_gt_s0_rows {s₀ x₁ x₂ y₁ y₂ : ℕ}
    (hr1 : x₁ + x₂ ≤ s₀) (hr2 : y₁ + y₂ ≤ s₀)
    (hgt : s₀ < pairOverlap x₁ x₂ y₁ y₂) :
    2 ≤ max x₁ x₂ ∧ 2 ≤ max y₁ y₂ := by
  unfold pairOverlap at hgt
  constructor
  · by_contra h
    push Not at h
    have hx1 : x₁ ≤ 1 := by have := le_max_left x₁ x₂; omega
    have hx2 : x₂ ≤ 1 := by have := le_max_right x₁ x₂; omega
    nlinarith
  · by_contra h
    push Not at h
    have hy1 : y₁ ≤ 1 := by have := le_max_left y₁ y₂; omega
    have hy2 : y₂ ≤ 1 := by have := le_max_right y₁ y₂; omega
    nlinarith

/-- Lemma 5.2(3): If `d(e, f) < s₀^2`, at least one diagonal pair has both entries `≥ 2`,
and no diagonal pair with both entries `≥ 2` contains an entry in `[3, s₀ - 1]`, then
`d(e, f) ≤ 2 s₀` and at least one entry equals `2`. -/
theorem pairOverlap_no_mid_le_two_s0 {s₀ x₁ x₂ y₁ y₂ : ℕ} (hs₀ : 3 ≤ s₀)
    (hr1 : x₁ + x₂ ≤ s₀) (hr2 : y₁ + y₂ ≤ s₀)
    (hc1 : x₁ + y₁ ≤ s₀) (hc2 : x₂ + y₂ ≤ s₀)
    (hlt : pairOverlap x₁ x₂ y₁ y₂ < s₀ ^ 2)
    (hdiag : (2 ≤ x₁ ∧ 2 ≤ y₂) ∨ (2 ≤ x₂ ∧ 2 ≤ y₁))
    (hnomid1 : 2 ≤ x₁ → 2 ≤ y₂ → ¬ (3 ≤ x₁ ∧ x₁ ≤ s₀ - 1) ∧ ¬ (3 ≤ y₂ ∧ y₂ ≤ s₀ - 1))
    (hnomid2 : 2 ≤ x₂ → 2 ≤ y₁ → ¬ (3 ≤ x₂ ∧ x₂ ≤ s₀ - 1) ∧ ¬ (3 ≤ y₁ ∧ y₁ ≤ s₀ - 1)) :
    pairOverlap x₁ x₂ y₁ y₂ ≤ 2 * s₀ ∧ (x₁ = 2 ∨ x₂ = 2 ∨ y₁ = 2 ∨ y₂ = 2) := by
  unfold pairOverlap at hlt ⊢
  rcases hdiag with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
  · have ⟨hm1, hm2⟩ := hnomid1 hx1 hy2
    have hx1_cases : x₁ = 2 ∨ x₁ = s₀ := by omega
    have hy2_cases : y₂ = 2 ∨ y₂ = s₀ := by omega
    rcases hx1_cases with rfl | rfl
    · rcases hy2_cases with rfl | rfl
      · -- x₁ = 2, y₂ = 2
        refine ⟨?_, Or.inl rfl⟩
        by_cases hother : 2 ≤ x₂ ∧ 2 ≤ y₁
        · have ⟨hm3, hm4⟩ := hnomid2 hother.1 hother.2
          have hx2_eq : x₂ = 2 := by omega
          have hy1_eq : y₁ = 2 := by omega
          rw [hx2_eq, hy1_eq]; omega
        · -- min(x₂, y₁) ≤ 1
          have hmin : x₂ ≤ 1 ∨ y₁ ≤ 1 := by omega
          rcases hmin with hx2_le | hy1_le
          · nlinarith
          · nlinarith
      · -- x₁ = 2, y₂ = s₀
        have hx2_0 : x₂ = 0 := by omega
        have hy1_0 : y₁ = 0 := by omega
        subst hx2_0; subst hy1_0
        exact ⟨by linarith, Or.inl rfl⟩
    · rcases hy2_cases with rfl | rfl
      · -- x₁ = s₀, y₂ = 2
        have hx2_0 : x₂ = 0 := by omega
        have hy1_0 : y₁ = 0 := by omega
        subst hx2_0; subst hy1_0
        exact ⟨by linarith, Or.inr (Or.inr (Or.inr rfl))⟩
      · -- x₁ = s₀, y₂ = s₀ contradicts d < s₀^2
        nlinarith
  · have ⟨hm3, hm4⟩ := hnomid2 hx2 hy1
    have hx2_cases : x₂ = 2 ∨ x₂ = s₀ := by omega
    have hy1_cases : y₁ = 2 ∨ y₁ = s₀ := by omega
    rcases hx2_cases with rfl | rfl
    · rcases hy1_cases with rfl | rfl
      · refine ⟨?_, Or.inr (Or.inl rfl)⟩
        by_cases hother : 2 ≤ x₁ ∧ 2 ≤ y₂
        · have ⟨hm1, hm2⟩ := hnomid1 hother.1 hother.2
          have hx1_eq : x₁ = 2 := by omega
          have hy2_eq : y₂ = 2 := by omega
          rw [hx1_eq, hy2_eq]; omega
        · have hmin : x₁ ≤ 1 ∨ y₂ ≤ 1 := by omega
          rcases hmin with hx1_le | hy2_le
          · nlinarith
          · nlinarith
      · have hx1_0 : x₁ = 0 := by omega
        have hy2_0 : y₂ = 0 := by omega
        subst hx1_0; subst hy2_0
        exact ⟨by linarith, Or.inr (Or.inl rfl)⟩
    · rcases hy1_cases with rfl | rfl
      · have hx1_0 : x₁ = 0 := by omega
        have hy2_0 : y₂ = 0 := by omega
        subst hx1_0; subst hy2_0
        exact ⟨by linarith, Or.inr (Or.inr (Or.inl rfl))⟩
      · nlinarith

/-- Contingency-table matrix wrapper for Lemma 5.2(1): for ANY `m₀ × m₀` contingency table
`C` with row/column sums `≤ s₀` (`s₀ ≥ 3`) and any `i ≠ i'`, `j ≠ j'`, if
`d(e, f) = C i j * C i' j' + C i j' * C i' j < s₀^2`, then `d(e, f) ≤ s₀^2 - s₀`. -/
theorem contingency_table_pairOverlap_gap {m₀ s₀ : ℕ} (hs₀ : 3 ≤ s₀)
    (C : Fin m₀ → Fin m₀ → ℕ)
    (hrow : ∀ i, ∑ j : Fin m₀, C i j ≤ s₀)
    (hcol : ∀ j, ∑ i : Fin m₀, C i j ≤ s₀)
    {i i' j j' : Fin m₀} (hi : i ≠ i') (hj : j ≠ j')
    (hlt : pairOverlap (C i j) (C i j') (C i' j) (C i' j') < s₀ ^ 2) :
    pairOverlap (C i j) (C i j') (C i' j) (C i' j') ≤ s₀ ^ 2 - s₀ := by
  have hsum2_row : ∀ r : Fin m₀, C r j + C r j' ≤ s₀ := by
    intro r
    calc
      C r j + C r j' = ∑ c ∈ ({j, j'} : Finset (Fin m₀)), C r c := by
        rw [Finset.sum_pair hj]
      _ ≤ ∑ c : Fin m₀, C r c := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ s₀ := hrow r
  have hsum2_col : ∀ c : Fin m₀, C i c + C i' c ≤ s₀ := by
    intro c
    calc
      C i c + C i' c = ∑ r ∈ ({i, i'} : Finset (Fin m₀)), C r c := by
        rw [Finset.sum_pair hi]
      _ ≤ ∑ r : Fin m₀, C r c := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ s₀ := hcol c
  exact pairOverlap_gap_le hs₀ (hsum2_row i) (hsum2_row i') (hsum2_col j) (hsum2_col j') hlt

end HadwigerGnp
