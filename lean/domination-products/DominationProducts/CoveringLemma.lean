module

public import DominationProducts.Defs
public import Mathlib.Tactic

/-!
# Regularity-Free Concave Greedy--Fractional-Matching Cover Lemma

Formalizes the regularity-free concave greedy--fractional-matching cover lemma
for finite simple graphs and arbitrary fractional covers:
if $F_0 \subseteq V(H)$, $R \subseteq F_0$, and $x : V(H) \to \mathbb{R}_{\ge 0}$ satisfies
$m := \sum_{v \in F_0} x(v) > 0$ and $\sum_{v \in N_H[q] \cap F_0} x(v) \ge 1$ for every
$q \in R$, then there exists $D \subseteq F_0$ covering $R$ with
$$
  |D| \le m \, G\!\left(\frac{|R|}{m}\right),
$$
where $G$ is the concave piecewise-linear covering function (`coveringG`) with slopes
$1, \frac{1}{3}, \frac{1}{3}, \frac{1}{4}, \frac{1}{5}, \dots$ ($G(m) = H_m - \frac{1}{6}$
for integers $m \ge 2$).

Also provides:
- `four_mul_coveringG_sub_le`: $\max_{u \ge 0} (4 G(u) - u) \le \frac{11}{3}$
- `exists_matching_ge_two_thirds_weight`: elementary $2/3$ fractional-to-integral matching bound
- `regularity_free_cover_lemma`, `domNum_le_add_coveringG`, `domNum_le_coveringG_of_fracDom`
- Uniform-degree specializations `concave_greedy_matching_cover` and `domNum_le_coveringG`
-/

@[expose] public section

namespace DominationProducts

open Finset

/-! ### 1. Concave Covering Function `coveringG` and Analytic Properties -/

/-- Slope of the covering function $G$ on $(j - 1, j]$ (`j ≥ 1`):
`1` for `j = 1`, `1/3` for `j = 2`, and `1/j` for `j ≥ 3`. -/
noncomputable def coveringGSlope (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1
  else if j = 2 then 1 / 3
  else 1 / (j : ℝ)

/-- Harmonic number $H_m = \sum_{j=1}^m \frac{1}{j}$. -/
noncomputable def harmonic (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

lemma harmonic_zero : harmonic 0 = 0 := by simp [harmonic]

lemma harmonic_succ (m : ℕ) : harmonic (m + 1) = harmonic m + 1 / ((m + 1 : ℕ) : ℝ) := by
  simp [harmonic, Finset.sum_range_succ]

/-- Piecewise-linear concave covering function $G : \mathbb{R} \to \mathbb{R}$
with $G(0) = 0$ and slope `coveringGSlope j` on $(j - 1, j]$. -/
noncomputable def coveringG (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else
    let m : ℕ := Nat.floor u
    (∑ j ∈ Finset.range m, coveringGSlope (j + 1)) +
      (u - (m : ℝ)) * coveringGSlope (m + 1)

lemma coveringGSlope_pos {j : ℕ} (hj : 1 ≤ j) : 0 < coveringGSlope j := by
  unfold coveringGSlope
  have h0 : j ≠ 0 := by omega
  simp only [h0, ↓reduceIte]
  split_ifs <;> positivity

lemma coveringGSlope_le_one (j : ℕ) : coveringGSlope j ≤ 1 := by
  unfold coveringGSlope
  split_ifs with h0 h1 h2
  · norm_num
  · norm_num
  · norm_num
  · have hj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    exact div_le_one_of_le₀ hj (by linarith)

lemma coveringG_nat (m : ℕ) :
    coveringG (m : ℝ) = ∑ j ∈ Finset.range m, coveringGSlope (j + 1) := by
  unfold coveringG
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : ¬ ((m : ℝ) ≤ 0) := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
      linarith
    simp [hpos, Nat.floor_natCast]

lemma coveringG_zero : coveringG 0 = 0 := by
  simp [coveringG]

lemma coveringG_one : coveringG 1 = 1 := by
  have h := coveringG_nat 1
  simp [coveringGSlope] at h ⊢
  exact h

/-- Exact harmonic identity: for every integer $m \ge 2$, $G(m) = H_m - \frac{1}{6}$. -/
theorem coveringG_nat_ge_two {m : ℕ} (hm : 2 ≤ m) :
    coveringG (m : ℝ) = harmonic m - 1 / 6 := by
  rw [coveringG_nat]
  induction m, hm using Nat.le_induction with
  | base =>
    simp [harmonic, Finset.sum_range_succ, coveringGSlope]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    have hslope : coveringGSlope (k + 1) = 1 / ((k + 1 : ℕ) : ℝ) := by
      unfold coveringGSlope
      have h0 : k + 1 ≠ 0 := by omega
      have h1 : k + 1 ≠ 1 := by omega
      have h2 : k + 1 ≠ 2 := by omega
      simp only [h0, h1, h2, ↓reduceIte]
    rw [hslope]
    ring

lemma coveringG_eq_on_unit {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : coveringG u = u := by
  by_cases hlt : u < 1
  · by_cases hz : u = 0
    · subst hz; exact coveringG_zero
    · have hpos : ¬ (u ≤ 0) := by
        have : 0 < u := lt_of_le_of_ne h0 (Ne.symm hz)
        linarith
      have hfl : Nat.floor u = 0 := Nat.floor_eq_zero.mpr hlt
      unfold coveringG
      simp [hpos, hfl, coveringGSlope]
  · have hu1 : u = 1 := le_antisymm h1 (not_lt.mp hlt)
    subst hu1
    exact coveringG_one

lemma coveringG_eq_on_one_two {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 2) :
    coveringG u = 1 + (u - 1) / 3 := by
  by_cases hlt : u < 2
  · have hpos : ¬ (u ≤ 0) := by linarith
    have hfl : Nat.floor u = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      constructor <;> norm_num <;> linarith
    unfold coveringG
    simp [hpos, hfl, coveringGSlope]
    ring
  · have hu2 : u = 2 := le_antisymm h2 (not_lt.mp hlt)
    subst hu2
    have h := coveringG_nat 2
    norm_num [Finset.sum_range_succ, coveringGSlope] at h ⊢
    linarith

lemma coveringG_eq_le_two {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) :
    coveringG u = u - (2 / 3 : ℝ) * max 0 (u - 1) := by
  by_cases h1 : u ≤ 1
  · rw [coveringG_eq_on_unit h0 h1, max_eq_left (by linarith)]
    ring
  · push Not at h1
    rw [coveringG_eq_on_one_two (le_of_lt h1) h2, max_eq_right (by linarith)]
    ring

lemma coveringGSlope_ge_inv {j h : ℕ} (hj : 1 ≤ j) (hh : 3 ≤ h) (hjh : j ≤ h) :
    (1 : ℝ) / (h : ℝ) ≤ coveringGSlope j := by
  unfold coveringGSlope
  have h0 : j ≠ 0 := by omega
  simp only [h0, ↓reduceIte]
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  split_ifs with h1 h2
  · rw [div_le_one hh_pos]
    exact_mod_cast (show 1 ≤ h by omega)
  · have hh3 : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    exact one_div_le_one_div_of_le (by norm_num) hh3
  · have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hjh_r : (j : ℝ) ≤ (h : ℝ) := by exact_mod_cast hjh
    exact one_div_le_one_div_of_le hj_pos hjh_r

private lemma coveringG_unit_step {m : ℕ} {a c : ℝ}
    (hma : (m : ℝ) ≤ a) (hac : a ≤ c) (hcm : c ≤ (m : ℝ) + 1) :
    coveringG c - coveringG a = (c - a) * coveringGSlope (m + 1) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have ha_eq : coveringG a = coveringG (m : ℝ) + (a - (m : ℝ)) * coveringGSlope (m + 1) := by
    by_cases hlt : a < (m : ℝ) + 1
    · by_cases ha0 : a = 0
      · have hm_eq : m = 0 := by
          have : (m : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm this hm0
        subst hm_eq; subst ha0
        simp [coveringG_zero]
      · have hapos : ¬ (a ≤ 0) := by
          have : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm ha0)
          linarith
        have hfl : Nat.floor a = m := (Nat.floor_eq_iff (by linarith)).mpr ⟨hma, hlt⟩
        rw [coveringG_nat]
        conv_lhs => unfold coveringG
        simp only [hapos, ↓reduceIte, hfl]
    · have ham1 : a = (m : ℝ) + 1 := le_antisymm (by linarith) (not_lt.mp hlt)
      rw [ham1, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
          coveringG_nat (m + 1), Finset.sum_range_succ, ← coveringG_nat m]
      push_cast; ring
  have hc_eq : coveringG c = coveringG (m : ℝ) + (c - (m : ℝ)) * coveringGSlope (m + 1) := by
    by_cases hlt : c < (m : ℝ) + 1
    · by_cases hc0 : c = 0
      · have hm_eq : m = 0 := by
          have : (m : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm this hm0
        subst hm_eq; subst hc0
        simp [coveringG_zero]
      · have hcpos : ¬ (c ≤ 0) := by
          have : 0 < c := lt_of_le_of_ne (by linarith) (Ne.symm hc0)
          linarith
        have hfl : Nat.floor c = m := (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, hlt⟩
        rw [coveringG_nat]
        conv_lhs => unfold coveringG
        simp only [hcpos, ↓reduceIte, hfl]
    · have hcm1 : c = (m : ℝ) + 1 := le_antisymm hcm (not_lt.mp hlt)
      rw [hcm1, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
          coveringG_nat (m + 1), Finset.sum_range_succ, ← coveringG_nat m]
      push_cast; ring
  rw [hc_eq, ha_eq]
  ring

private lemma coveringG_mono_aux :
    ∀ k : ℕ, ∀ {a c : ℝ}, 0 ≤ a → a ≤ c → Nat.floor c - Nat.floor a ≤ k →
      coveringG a ≤ coveringG c
  | 0, a, c, ha, hac, hk => by
    by_cases heq : a = c
    · subst heq; exact le_rfl
    · set m := Nat.floor a
      have hm_le_a : (m : ℝ) ≤ a := Nat.floor_le ha
      have hfl_le : Nat.floor c ≤ m := by omega
      have hc_le : c ≤ (m : ℝ) + 1 := by
        have h1 : c < (Nat.floor c : ℝ) + 1 := Nat.lt_floor_add_one c
        have h2 : (Nat.floor c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfl_le
        linarith
      have hstep := coveringG_unit_step hm_le_a hac hc_le
      have hpos : 0 ≤ (c - a) * coveringGSlope (m + 1) :=
        mul_nonneg (by linarith) (coveringGSlope_pos (by omega)).le
      linarith
  | k + 1, a, c, ha, hac, hk => by
    by_cases hfl : Nat.floor c ≤ Nat.floor a
    · exact coveringG_mono_aux 0 ha hac (by omega)
    · set m := Nat.floor a
      have hm_le_a : (m : ℝ) ≤ a := Nat.floor_le ha
      have ha_lt_m1 : a < (m : ℝ) + 1 := Nat.lt_floor_add_one a
      have hm1_le_c : (m : ℝ) + 1 ≤ c := by
        have h1 : m + 1 ≤ Nat.floor c := by omega
        have h2 : ((m + 1 : ℕ) : ℝ) ≤ (Nat.floor c : ℝ) := by exact_mod_cast h1
        have h3 : (Nat.floor c : ℝ) ≤ c := Nat.floor_le (by linarith)
        push_cast at h2; linarith
      have hstep1 : coveringG a ≤ coveringG ((m : ℝ) + 1) := by
        have hs := coveringG_unit_step hm_le_a (le_of_lt ha_lt_m1) le_rfl
        have hpos : 0 ≤ ((m : ℝ) + 1 - a) * coveringGSlope (m + 1) :=
          mul_nonneg (by linarith) (coveringGSlope_pos (by omega)).le
        linarith
      have hfl_m1 : Nat.floor ((m : ℝ) + 1) = m + 1 := by
        rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      have hstep2 : coveringG ((m : ℝ) + 1) ≤ coveringG c :=
        coveringG_mono_aux k (by positivity) hm1_le_c (by rw [hfl_m1]; omega)
      exact hstep1.trans hstep2

/-- Monotonicity of `coveringG` on $[0, \infty)$. -/
theorem coveringG_mono {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    coveringG a ≤ coveringG c :=
  coveringG_mono_aux (Nat.floor c - Nat.floor a) ha hac le_rfl

private lemma coveringG_sub_ge_mul_inv_aux :
    ∀ k : ℕ, ∀ {a c : ℝ} {h : ℕ},
      0 ≤ a → a ≤ c → 3 ≤ h → c ≤ (h : ℝ) →
      Nat.floor c - Nat.floor a ≤ k →
      (c - a) / (h : ℝ) ≤ coveringG c - coveringG a
  | 0, a, c, h, ha, hac, hh, hch, hk => by
    by_cases heq : a = c
    · subst heq; simp
    · have hlt : a < c := lt_of_le_of_ne hac heq
      set m := Nat.floor a
      have hm_le_a : (m : ℝ) ≤ a := Nat.floor_le ha
      have hfl_le : Nat.floor c ≤ m := by omega
      have hc_le : c ≤ (m : ℝ) + 1 := by
        have h1 : c < (Nat.floor c : ℝ) + 1 := Nat.lt_floor_add_one c
        have h2 : (Nat.floor c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfl_le
        linarith
      have hmh : m + 1 ≤ h := by
        have hmlt : (m : ℝ) < (h : ℝ) := by linarith
        have : m < h := by exact_mod_cast hmlt
        omega
      rw [coveringG_unit_step hm_le_a hac hc_le, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (coveringGSlope_ge_inv (by omega) hh hmh) (by linarith)
  | k + 1, a, c, h, ha, hac, hh, hch, hk => by
    by_cases hfl : Nat.floor c ≤ Nat.floor a
    · exact coveringG_sub_ge_mul_inv_aux 0 ha hac hh hch (by omega)
    · set m := Nat.floor a
      have hm_le_a : (m : ℝ) ≤ a := Nat.floor_le ha
      have ha_lt_m1 : a < (m : ℝ) + 1 := Nat.lt_floor_add_one a
      have hm1_le_c : (m : ℝ) + 1 ≤ c := by
        have h1 : m + 1 ≤ Nat.floor c := by omega
        have h2 : ((m + 1 : ℕ) : ℝ) ≤ (Nat.floor c : ℝ) := by exact_mod_cast h1
        have h3 : (Nat.floor c : ℝ) ≤ c := Nat.floor_le (by linarith)
        push_cast at h2; linarith
      have hmh : m + 1 ≤ h := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hstep1 : ((m : ℝ) + 1 - a) / (h : ℝ) ≤ coveringG ((m : ℝ) + 1) - coveringG a := by
        rw [coveringG_unit_step hm_le_a (le_of_lt ha_lt_m1) le_rfl, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (coveringGSlope_ge_inv (by omega) hh hmh) (by linarith)
      have hfl_m1 : Nat.floor ((m : ℝ) + 1) = m + 1 := by
        rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      have hstep2 : (c - ((m : ℝ) + 1)) / (h : ℝ) ≤ coveringG c - coveringG ((m : ℝ) + 1) :=
        coveringG_sub_ge_mul_inv_aux k (by positivity) hm1_le_c hh hch (by rw [hfl_m1]; omega)
      have hadd : (c - a) / (h : ℝ) = ((m : ℝ) + 1 - a) / (h : ℝ) + (c - ((m : ℝ) + 1)) / (h : ℝ) := by ring
      linarith

/-- If $0 \le a \le c \le h$ with $h \ge 3$, then $G(c) - G(a) \ge (c - a) / h$. -/
lemma coveringG_sub_ge_mul_inv {a c : ℝ} {h : ℕ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hh : 3 ≤ h) (hch : c ≤ (h : ℝ)) :
    (c - a) / (h : ℝ) ≤ coveringG c - coveringG a :=
  coveringG_sub_ge_mul_inv_aux (Nat.floor c - Nat.floor a) ha hac hh hch le_rfl

/-- Extremal inequality for the universal `11/12` classical gap bound:
$\max_{u \ge 0} (4 G(u) - u) = \frac{11}{3}$ (attained on $u \in [3, 4]$). -/
theorem four_mul_coveringG_sub_le {u : ℝ} (hu : 0 ≤ u) :
    4 * coveringG u - u ≤ 11 / 3 := by
  by_cases h1 : u ≤ 1
  · rw [coveringG_eq_on_unit hu h1]; linarith
  · push Not at h1
    by_cases h2 : u ≤ 2
    · rw [coveringG_eq_on_one_two (le_of_lt h1) h2]; linarith
    · push Not at h2
      have hpos : ¬ (u ≤ 0) := by linarith
      set m : ℕ := Nat.floor u
      have hm_le : (m : ℝ) ≤ u := Nat.floor_le hu
      have hu_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
      have hm_ge2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
      have hGu : coveringG u = harmonic m - 1 / 6 + (u - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
        have hslope : coveringGSlope (m + 1) = 1 / ((m + 1 : ℕ) : ℝ) := by
          unfold coveringGSlope
          have h0 : m + 1 ≠ 0 := by omega
          have ha1 : m + 1 ≠ 1 := by omega
          have ha2 : m + 1 ≠ 2 := by omega
          simp only [h0, ha1, ha2, ↓reduceIte]
        have hm_val := coveringG_nat_ge_two hm_ge2
        have hbase : coveringG u - coveringG (m : ℝ) = (u - (m : ℝ)) * coveringGSlope (m + 1) :=
          coveringG_unit_step le_rfl hm_le (le_of_lt hu_lt)
        rw [hslope, hm_val] at hbase
        have : (u - (m : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ)) = (u - (m : ℝ)) / ((m + 1 : ℕ) : ℝ) := by ring
        linarith
      rw [hGu]
      by_cases hm2 : m = 2
      · rw [hm2] at hm_le hu_lt ⊢
        simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
        norm_num at hm_le hu_lt ⊢
        linarith
      · by_cases hm3 : m = 3
        · rw [hm3] at hm_le hu_lt ⊢
          simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
          norm_num at hm_le hu_lt ⊢
          linarith
        · have hm4 : 4 ≤ m := by omega
          have hind : ∀ k : ℕ, 4 ≤ k → 4 * (harmonic k - 1 / 6) - (k : ℝ) ≤ 11 / 3 := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base =>
              simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
              norm_num
            | succ k hk ih =>
              rw [harmonic_succ]
              have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              have hstep : 4 * (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
                rw [mul_one_div, div_le_one hkpos]
                have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                push_cast; linarith
              push_cast at hstep ⊢
              linarith
          have hbase := hind m hm4
          have hfrac_le : 4 * ((u - (m : ℝ)) / ((m + 1 : ℕ) : ℝ)) ≤ u - (m : ℝ) := by
            have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hm1_ge4 : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
              have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
              push_cast; linarith
            have hum : 0 ≤ u - (m : ℝ) := by linarith
            rw [mul_div_assoc', div_le_iff₀ hm1_pos]
            nlinarith
          linarith

/-! ### 2. Elementary $2/3$ Fractional-to-Integral Matching Bound -/

/-- A matching on `R` with respect to adjacency `adj`: a pairwise-disjoint collection of
2-element subsets `{a, b} ⊆ R` with `adj a b`. -/
def IsMatchingOn {W : Type*} [DecidableEq W]
    (adj : W → W → Prop) (R : Finset W) (M : Finset (Finset W)) : Prop :=
  (∀ e ∈ M, ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ adj a b ∧ e = {a, b}) ∧
  (M : Set (Finset W)).PairwiseDisjoint id

lemma isMatchingOn_subset_powerset {W : Type*} [DecidableEq W]
    {adj : W → W → Prop} {R : Finset W}
    {MM : Finset (Finset W)} (hM : IsMatchingOn adj R MM) :
    MM ⊆ R.powerset := by
  intro e he
  rcases hM.1 e he with ⟨a, ha, b, hb, _, _, rfl⟩
  rw [Finset.mem_powerset]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

lemma card_biUnion_matching {W : Type*} [DecidableEq W]
    {adj : W → W → Prop} {R : Finset W} {M : Finset (Finset W)}
    (hM : IsMatchingOn adj R M) :
    (M.biUnion id).card = 2 * M.card := by
  rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hM.2 he₁ he₂ hne)]
  have h2 : ∀ e ∈ M, (id e).card = 2 := by
    intro e he
    rcases hM.1 e he with ⟨a, _, b, _, hab, _, rfl⟩
    exact Finset.card_pair hab
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma biUnion_matching_subset {W : Type*} [DecidableEq W]
    {adj : W → W → Prop} {R : Finset W} {M : Finset (Finset W)}
    (hM : IsMatchingOn adj R M) :
    M.biUnion id ⊆ R := by
  intro x hx
  rw [Finset.mem_biUnion] at hx
  rcases hx with ⟨e, he, hxe⟩
  rcases hM.1 e he with ⟨a, ha, b, hb, _, _, rfl⟩
  simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxe
  rcases hxe with rfl | rfl <;> assumption

/-- **Elementary $2/3$-Matching Theorem (No Polytope Theory Required):**
For any symmetric fractional matching $w : W \times W \to \mathbb{R}_{\ge 0}$ supported on `adj`
with $\sum_{v \in R} w(u, v) \le 1$ for every $u \in R$, there exists an integral matching $M$ on $R$
satisfying $\frac{1}{3} \sum_{x \in R} \sum_{y \in R} w(x, y) \le |M|$. -/
theorem exists_matching_ge_two_thirds_weight {W : Type*} [DecidableEq W]
    (adj : W → W → Prop) (R : Finset W) (w : W → W → ℝ)
    (hnonneg : ∀ x y, 0 ≤ w x y)
    (hsymm : ∀ x y, w x y = w y x)
    (hsupp : ∀ x y, 0 < w x y → x ≠ y ∧ adj x y)
    (hdeg1 : ∀ x ∈ R, ∑ y ∈ R, w x y ≤ 1) :
    ∃ M : Finset (Finset W), IsMatchingOn adj R M ∧
      (1 / 3 : ℝ) * (∑ x ∈ R, ∑ y ∈ R, w x y) ≤ (M.card : ℝ) := by
  classical
  let allM : Finset (Finset (Finset W)) :=
    R.powerset.powerset.filter (fun M => IsMatchingOn adj R M)
  have hempty : (∅ : Finset (Finset W)) ∈ allM := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image allM Finset.card ⟨∅, hempty⟩
  have hM : IsMatchingOn adj R M := (Finset.mem_filter.mp hM_mem).2
  have hmax : ∀ M', IsMatchingOn adj R M' → M'.card ≤ M.card := by
    intro M' hM'
    apply hM_max
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (isMatchingOn_subset_powerset hM'), hM'⟩
  set VM : Finset W := M.biUnion id
  set U : Finset W := R \ VM
  have hVM_sub : VM ⊆ R := biUnion_matching_subset hM
  have hUU_zero : ∀ u ∈ U, ∀ v ∈ U, w u v = 0 := by
    intro u hu v hv
    by_contra hne
    have hpos : 0 < w u v := lt_of_le_of_ne (hnonneg u v) (Ne.symm hne)
    obtain ⟨huv, hadj⟩ := hsupp u v hpos
    have huR : u ∈ R := (Finset.mem_sdiff.mp hu).1
    have hvR : v ∈ R := (Finset.mem_sdiff.mp hv).1
    have huVM : u ∉ VM := (Finset.mem_sdiff.mp hu).2
    have hvVM : v ∉ VM := (Finset.mem_sdiff.mp hv).2
    have hdisj : ∀ e ∈ M, Disjoint ({u, v} : Finset W) e := by
      intro e he
      rw [Finset.disjoint_left]
      intro z hz hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact huVM (Finset.mem_biUnion.mpr ⟨e, he, hze⟩)
      · exact hvVM (Finset.mem_biUnion.mpr ⟨e, he, hze⟩)
    have hnotmem : ({u, v} : Finset W) ∉ M := by
      intro hmem
      have hd := hdisj {u, v} hmem
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self u {v}) (Finset.mem_insert_self u {v})
    have hM' : IsMatchingOn adj R (insert {u, v} M) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact ⟨u, huR, v, hvR, huv, hadj, rfl⟩
        · exact hM.1 e heM
      · intro e₁ he₁ e₂ he₂ hne12
        simp only [Finset.coe_insert, Set.mem_insert_iff] at he₁ he₂
        rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
        · exact absurd rfl hne12
        · exact hdisj e₂ he₂
        · exact (hdisj e₁ he₁).symm
        · exact hM.2 he₁ he₂ hne12
    have hle := hmax _ hM'
    rw [Finset.card_insert_of_notMem hnotmem] at hle
    omega
  have hno_aug : ∀ e ∈ M, ∀ a b, e = {a, b} → a ∈ R → b ∈ R → a ≠ b →
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → 0 < w a u₁ → 0 < w b u₂ → False := by
    intro e he a b heq haR hbR hab u₁ hu₁ u₂ hu₂ hu12 hwa hwb
    obtain ⟨hau₁, hadj1⟩ := hsupp a u₁ hwa
    obtain ⟨hbu₂, hadj2⟩ := hsupp b u₂ hwb
    have hu₁R : u₁ ∈ R := (Finset.mem_sdiff.mp hu₁).1
    have hu₂R : u₂ ∈ R := (Finset.mem_sdiff.mp hu₂).1
    have hu₁VM : u₁ ∉ VM := (Finset.mem_sdiff.mp hu₁).2
    have hu₂VM : u₂ ∉ VM := (Finset.mem_sdiff.mp hu₂).2
    have ha_ne_u₂ : a ≠ u₂ := by
      intro h; subst h; exact hu₂VM (Finset.mem_biUnion.mpr ⟨e, he, by rw [heq]; simp⟩)
    have hb_ne_u₁ : b ≠ u₁ := by
      intro h; subst h; exact hu₁VM (Finset.mem_biUnion.mpr ⟨e, he, by rw [heq]; simp⟩)
    let e₁ : Finset W := {a, u₁}
    let e₂ : Finset W := {b, u₂}
    let M0 : Finset (Finset W) := M.erase e
    have hd12 : Disjoint e₁ e₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [e₁, e₂, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
      · exact hab rfl
      · exact ha_ne_u₂ rfl
      · exact hb_ne_u₁ rfl
      · exact hu12 rfl
    have hd10 : ∀ f ∈ M0, Disjoint e₁ f := by
      intro f hf
      have hfM : f ∈ M := (Finset.mem_erase.mp hf).2
      have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
      rw [Finset.disjoint_left]
      intro z hz1 hzf
      simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact Finset.disjoint_left.mp (hM.2 he hfM hfe.symm) (by rw [heq]; simp) hzf
      · exact hu₁VM (Finset.mem_biUnion.mpr ⟨f, hfM, hzf⟩)
    have hd20 : ∀ f ∈ M0, Disjoint e₂ f := by
      intro f hf
      have hfM : f ∈ M := (Finset.mem_erase.mp hf).2
      have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
      rw [Finset.disjoint_left]
      intro z hz2 hzf
      simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · exact Finset.disjoint_left.mp (hM.2 he hfM hfe.symm) (by rw [heq]; simp) hzf
      · exact hu₂VM (Finset.mem_biUnion.mpr ⟨f, hfM, hzf⟩)
    have he1_not_M0 : e₁ ∉ M0 := fun hm =>
      Finset.disjoint_left.mp (hd10 e₁ hm) (Finset.mem_insert_self a {u₁}) (Finset.mem_insert_self a {u₁})
    have he2_not_M0 : e₂ ∉ M0 := fun hm =>
      Finset.disjoint_left.mp (hd20 e₂ hm) (Finset.mem_insert_self b {u₂}) (Finset.mem_insert_self b {u₂})
    have he1_ne_e2 : e₁ ≠ e₂ := fun h =>
      Finset.disjoint_left.mp hd12 (Finset.mem_insert_self a {u₁}) (h ▸ Finset.mem_insert_self a {u₁})
    let M' : Finset (Finset W) := insert e₁ (insert e₂ M0)
    have hM' : IsMatchingOn adj R M' := by
      refine ⟨?_, ?_⟩
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact ⟨a, haR, u₁, hu₁R, hau₁, hadj1, rfl⟩
        · rcases Finset.mem_insert.mp hf with rfl | hf
          · exact ⟨b, hbR, u₂, hu₂R, hbu₂, hadj2, rfl⟩
          · exact hM.1 f (Finset.mem_erase.mp hf).2
      · intro f₁ hf₁ f₂ hf₂ hne12
        simp only [M', Finset.coe_insert, Set.mem_insert_iff] at hf₁ hf₂
        rcases hf₁ with rfl | rfl | hf₁ <;> rcases hf₂ with rfl | rfl | hf₂
        · exact absurd rfl hne12
        · exact hd12
        · exact hd10 f₂ hf₂
        · exact hd12.symm
        · exact absurd rfl hne12
        · exact hd20 f₂ hf₂
        · exact (hd10 f₁ hf₁).symm
        · exact (hd20 f₁ hf₁).symm
        · exact hM.2 (Finset.mem_erase.mp hf₁).2 (Finset.mem_erase.mp hf₂).2 hne12
    have hcard : M'.card = M.card + 1 := by
      have h1 : e₁ ∉ insert e₂ M0 := by
        simp [Finset.mem_insert, he1_ne_e2, he1_not_M0]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem he2_not_M0,
          Finset.card_erase_of_mem he]
      have hposM : 1 ≤ M.card := Finset.one_le_card.mpr ⟨e, he⟩
      omega
    have hle := hmax M' hM'
    omega
  have hedge_le_one : ∀ e ∈ M, ∑ x ∈ e, ∑ u ∈ U, w x u ≤ 1 := by
    intro e he
    rcases hM.1 e he with ⟨a, haR, b, hbR, hab, _, rfl⟩
    rw [Finset.sum_pair hab]
    by_cases hA : ∃ u₁ ∈ U, 0 < w a u₁
    · by_cases hB : ∃ u₂ ∈ U, 0 < w b u₂
      · rcases hA with ⟨u₁, hu₁, hwa₁⟩
        rcases hB with ⟨u₂, hu₂, hwb₂⟩
        have hu12 : u₁ = u₂ := by
          by_contra hne
          exact hno_aug {a, b} he a b rfl haR hbR hab u₁ hu₁ u₂ hu₂ hne hwa₁ hwb₂
        subst hu12
        have hsumA : ∑ u ∈ U, w a u = w a u₁ := by
          rw [Finset.sum_eq_single u₁]
          · intro u hu hne
            by_contra hnz
            have hpos : 0 < w a u := lt_of_le_of_ne (hnonneg a u) (Ne.symm hnz)
            exact hno_aug {a, b} he a b rfl haR hbR hab u hu u₁ hu₁ hne hpos hwb₂
          · intro hnot; exact absurd hu₁ hnot
        have hsumB : ∑ u ∈ U, w b u = w b u₁ := by
          rw [Finset.sum_eq_single u₁]
          · intro u hu hne
            by_contra hnz
            have hpos : 0 < w b u := lt_of_le_of_ne (hnonneg b u) (Ne.symm hnz)
            exact hno_aug {a, b} he a b rfl haR hbR hab u₁ hu₁ u hu hne.symm hwa₁ hpos
          · intro hnot; exact absurd hu₁ hnot
        rw [hsumA, hsumB, hsymm a u₁, hsymm b u₁]
        have hsub : ({a, b} : Finset W) ⊆ R := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        calc w u₁ a + w u₁ b
            = ∑ v ∈ ({a, b} : Finset W), w u₁ v := (Finset.sum_pair hab).symm
          _ ≤ ∑ v ∈ R, w u₁ v := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hnonneg u₁ v)
          _ ≤ 1 := hdeg1 u₁ (Finset.mem_sdiff.mp hu₁).1
      · push Not at hB
        have hsumB : ∑ u ∈ U, w b u = 0 :=
          Finset.sum_eq_zero (fun u hu => le_antisymm (hB u hu) (hnonneg b u))
        rw [hsumB, add_zero]
        exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun u _ _ => hnonneg a u)).trans (hdeg1 a haR)
    · push Not at hA
      have hsumA : ∑ u ∈ U, w a u = 0 :=
        Finset.sum_eq_zero (fun u hu => le_antisymm (hA u hu) (hnonneg a u))
      rw [hsumA, zero_add]
      exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun u _ _ => hnonneg b u)).trans (hdeg1 b hbR)
  have hEMU : ∑ x ∈ VM, ∑ u ∈ U, w x u ≤ (M.card : ℝ) := by
    rw [show VM = M.biUnion id from rfl,
        Finset.sum_biUnion (fun e₁ he₁ e₂ he₂ hne => hM.2 he₁ he₂ hne)]
    calc ∑ e ∈ M, ∑ x ∈ id e, ∑ u ∈ U, w x u
        ≤ ∑ _e ∈ M, (1 : ℝ) := Finset.sum_le_sum hedge_le_one
      _ = (M.card : ℝ) := by simp
  have hEMR : ∑ x ∈ VM, ∑ y ∈ R, w x y ≤ 2 * (M.card : ℝ) := by
    calc ∑ x ∈ VM, ∑ y ∈ R, w x y
        ≤ ∑ _x ∈ VM, (1 : ℝ) := Finset.sum_le_sum (fun x hx => hdeg1 x (hVM_sub hx))
      _ = (VM.card : ℝ) := by simp
      _ = 2 * (M.card : ℝ) := by rw [card_biUnion_matching hM]; push_cast; ring
  have hsplit : ∑ x ∈ R, ∑ y ∈ R, w x y =
      (∑ x ∈ VM, ∑ y ∈ R, w x y) + (∑ u ∈ U, ∑ y ∈ R, w u y) := by
    rw [← Finset.sum_sdiff hVM_sub, add_comm]
  have hUR_eq : ∑ u ∈ U, ∑ y ∈ R, w u y = ∑ x ∈ VM, ∑ u ∈ U, w x u := by
    have hinner : ∀ u ∈ U, ∑ y ∈ R, w u y = ∑ x ∈ VM, w u x := by
      intro u hu
      rw [← Finset.sum_sdiff hVM_sub]
      have h0 : ∑ v ∈ U, w u v = 0 := Finset.sum_eq_zero (fun v hv => hUU_zero u hu v hv)
      rw [h0, zero_add]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun u _ => hsymm u x))
  refine ⟨M, hM, ?_⟩
  linarith

/-! ### 3. Pair-and-Singleton Weight Normalization -/

private structure CoverWeights {W : Type*} [DecidableEq W]
    (adj : W → W → Prop) (R : Finset W) (B : ℝ) where
  w : W → W → ℝ
  s : W → ℝ
  w_nonneg : ∀ x y, 0 ≤ w x y
  s_nonneg : ∀ x, 0 ≤ s x
  w_symm : ∀ x y, w x y = w y x
  w_supp : ∀ x y, 0 < w x y → x ≠ y ∧ adj x y
  cov_ge : ∀ q ∈ R, 1 ≤ s q + ∑ q' ∈ R, w q q'
  tot_le : (1 / 2 : ℝ) * (∑ q ∈ R, ∑ q' ∈ R, w q q') + ∑ q ∈ R, s q ≤ B

private lemma normalize_cover_weights_aux {W : Type*} [DecidableEq W]
    {adj : W → W → Prop} {R : Finset W} {B : ℝ} :
    ∀ k : ℕ, ∀ cw : CoverWeights adj R B,
      (R.filter (fun q => 1 < cw.s q + ∑ q' ∈ R, cw.w q q')).card ≤ k →
      ∃ cw' : CoverWeights adj R B, ∀ q ∈ R, cw'.s q + ∑ q' ∈ R, cw'.w q q' = 1
  | 0, cw, hk => by
    refine ⟨cw, fun q hq => ?_⟩
    have hnot : ¬ (1 < cw.s q + ∑ q' ∈ R, cw.w q q') := by
      intro hgt
      have hmem : q ∈ R.filter (fun q => 1 < cw.s q + ∑ q' ∈ R, cw.w q q') :=
        Finset.mem_filter.mpr ⟨hq, hgt⟩
      have hpos : 0 < (R.filter (fun q => 1 < cw.s q + ∑ q' ∈ R, cw.w q q')).card :=
        Finset.card_pos.mpr ⟨q, hmem⟩
      omega
    exact le_antisymm (not_lt.mp hnot) (cw.cov_ge q hq)
  | k + 1, cw, hk => by
    classical
    let excess := R.filter (fun q => 1 < cw.s q + ∑ q' ∈ R, cw.w q q')
    by_cases hemp : excess = ∅
    · exact normalize_cover_weights_aux 0 cw (by simp [excess, hemp])
    · obtain ⟨q₀, hq₀_mem⟩ := Finset.ne_empty_iff_nonempty.mp hemp
      have hq₀ : q₀ ∈ R := (Finset.mem_filter.mp hq₀_mem).1
      have hgt : 1 < cw.s q₀ + ∑ q' ∈ R, cw.w q₀ q' := (Finset.mem_filter.mp hq₀_mem).2
      have hdiag : cw.w q₀ q₀ = 0 := by
        by_contra hne
        have hpos : 0 < cw.w q₀ q₀ := lt_of_le_of_ne (cw.w_nonneg q₀ q₀) (Ne.symm hne)
        exact (cw.w_supp q₀ q₀ hpos).1 rfl
      set S_pair : ℝ := ∑ q' ∈ R, cw.w q₀ q'
      have hS_nonneg : 0 ≤ S_pair := Finset.sum_nonneg (fun q' _ => cw.w_nonneg q₀ q')
      by_cases hcase : S_pair ≤ 1
      · let s1 : W → ℝ := fun x => if x = q₀ then 1 - S_pair else cw.s x
        have hs1_nonneg : ∀ x, 0 ≤ s1 x := by
          intro x; dsimp [s1]; split_ifs
          · linarith
          · exact cw.s_nonneg x
        have hcov1 : ∀ q ∈ R, 1 ≤ s1 q + ∑ q' ∈ R, cw.w q q' := by
          intro q hq; dsimp [s1]; split_ifs with h
          · subst h; linarith
          · exact cw.cov_ge q hq
        have htot1 : (1 / 2 : ℝ) * (∑ q ∈ R, ∑ q' ∈ R, cw.w q q') + ∑ q ∈ R, s1 q ≤ B := by
          have hsum_s : ∑ q ∈ R, s1 q ≤ ∑ q ∈ R, cw.s q := by
            apply Finset.sum_le_sum
            intro q _
            dsimp [s1]; split_ifs with h
            · subst h; linarith
            · exact le_rfl
          linarith [cw.tot_le]
        let cw1 : CoverWeights adj R B :=
          ⟨cw.w, s1, cw.w_nonneg, hs1_nonneg, cw.w_symm, cw.w_supp, hcov1, htot1⟩
        have hsub : R.filter (fun q => 1 < cw1.s q + ∑ q' ∈ R, cw1.w q q') ⊆ excess.erase q₀ := by
          intro q hq
          rw [Finset.mem_filter] at hq
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, hq.1, ?_⟩
          · intro hEq
            have h1 : cw1.s q + ∑ q' ∈ R, cw1.w q q' = 1 := by
              rw [hEq]; simp [cw1, s1, S_pair]
            linarith [hq.2]
          · have hne : q ≠ q₀ := by
              intro hEq
              have h1 : cw1.s q + ∑ q' ∈ R, cw1.w q q' = 1 := by
                rw [hEq]; simp [cw1, s1, S_pair]
              linarith [hq.2]
            simpa [cw1, s1, hne] using hq.2
        have hcard : (R.filter (fun q => 1 < cw1.s q + ∑ q' ∈ R, cw1.w q q')).card ≤ k := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hq₀_mem] at h1
          have hpos : 1 ≤ excess.card := Finset.one_le_card.mpr ⟨q₀, hq₀_mem⟩
          have hk_ex : excess.card ≤ k + 1 := hk
          omega
        exact normalize_cover_weights_aux k cw1 hcard
      · push Not at hcase
        have hS_pos : 0 < S_pair := by linarith
        set α : ℝ := 1 / S_pair
        have hα_pos : 0 < α := by positivity
        have hα_lt1 : α < 1 := (div_lt_one hS_pos).mpr hcase
        have h1mα_pos : 0 < 1 - α := by linarith
        let w1 : W → W → ℝ := fun x y =>
          if x = q₀ ∨ y = q₀ then α * cw.w x y else cw.w x y
        let s1 : W → ℝ := fun x =>
          if x = q₀ then 0 else cw.s x + (1 - α) * cw.w q₀ x
        have hw1_nonneg : ∀ x y, 0 ≤ w1 x y := by
          intro x y; dsimp [w1]; split_ifs
          · exact mul_nonneg (le_of_lt hα_pos) (cw.w_nonneg x y)
          · exact cw.w_nonneg x y
        have hs1_nonneg : ∀ x, 0 ≤ s1 x := by
          intro x; dsimp [s1]; split_ifs
          · exact le_rfl
          · exact add_nonneg (cw.s_nonneg x) (mul_nonneg (le_of_lt h1mα_pos) (cw.w_nonneg q₀ x))
        have hw1_symm : ∀ x y, w1 x y = w1 y x := by
          intro x y; dsimp [w1]
          by_cases hx : x = q₀ <;> by_cases hy : y = q₀
          · simp [hx, hy]
          · simp [hx, hy]; left; exact cw.w_symm q₀ y
          · simp [hx, hy]; left; exact cw.w_symm x q₀
          · simp [hx, hy]; exact cw.w_symm x y
        have hw1_supp : ∀ x y, 0 < w1 x y → x ≠ y ∧ adj x y := by
          intro x y hpos; dsimp [w1] at hpos; split_ifs at hpos
          · exact cw.w_supp x y (pos_of_mul_pos_right hpos (le_of_lt hα_pos))
          · exact cw.w_supp x y hpos
        have hcov_q₀ : s1 q₀ + ∑ q' ∈ R, w1 q₀ q' = 1 := by
          have hsum : ∑ q' ∈ R, w1 q₀ q' = α * S_pair := by
            simp only [w1, true_or, ↓reduceIte, ← Finset.mul_sum, S_pair]
          simp only [s1, ↓reduceIte, zero_add, hsum, α]
          field_simp [ne_of_gt hS_pos]
        have hcov_other : ∀ q ∈ R, q ≠ q₀ →
            s1 q + ∑ q' ∈ R, w1 q q' = cw.s q + ∑ q' ∈ R, cw.w q q' := by
          intro q hq hne
          have hsum_diff : ∑ q' ∈ R, w1 q q' = (∑ q' ∈ R, cw.w q q') - (1 - α) * cw.w q₀ q := by
            have hterm : ∀ q' ∈ R, w1 q q' = cw.w q q' - (if q' = q₀ then (1 - α) * cw.w q q₀ else 0) := by
              intro q' _
              dsimp [w1]
              by_cases h' : q' = q₀
              · subst h'; simp [hne]; ring
              · simp [hne, h']
            rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' R q₀]
            simp [hq₀, cw.w_symm q q₀]
          simp only [s1, hne, ↓reduceIte, hsum_diff]
          ring
        have hcov1 : ∀ q ∈ R, 1 ≤ s1 q + ∑ q' ∈ R, w1 q q' := by
          intro q hq
          by_cases hne : q = q₀
          · subst hne; rw [hcov_q₀]
          · rw [hcov_other q hq hne]; exact cw.cov_ge q hq
        have htot1 : (1 / 2 : ℝ) * (∑ q ∈ R, ∑ q' ∈ R, w1 q q') + ∑ q ∈ R, s1 q ≤ B := by
          have hpair_diff : ∑ q ∈ R, ∑ q' ∈ R, w1 q q' =
              (∑ q ∈ R, ∑ q' ∈ R, cw.w q q') - 2 * (1 - α) * S_pair := by
            have h1 : ∑ q ∈ R, ∑ q' ∈ R, (cw.w q q' - w1 q q') = 2 * (1 - α) * S_pair := by
              rw [← Finset.add_sum_erase _ _ hq₀]
              have hq0_row : ∑ q' ∈ R, (cw.w q₀ q' - w1 q₀ q') = (1 - α) * S_pair := by
                have ht : ∀ q' ∈ R, cw.w q₀ q' - w1 q₀ q' = (1 - α) * cw.w q₀ q' := by
                  intro q' _; simp [w1]; ring
                rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
              have hrest : ∑ q ∈ R.erase q₀, ∑ q' ∈ R, (cw.w q q' - w1 q q') = (1 - α) * S_pair := by
                have hrow : ∀ q ∈ R.erase q₀, ∑ q' ∈ R, (cw.w q q' - w1 q q') = (1 - α) * cw.w q₀ q := by
                  intro q hq
                  have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
                  have ht : ∀ q' ∈ R, cw.w q q' - w1 q q' = if q' = q₀ then (1 - α) * cw.w q₀ q else 0 := by
                    intro q' _
                    dsimp [w1]
                    by_cases h' : q' = q₀
                    · rw [h']; simp [hne, cw.w_symm q q₀]; ring
                    · simp [hne, h']
                  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' R q₀]
                  simp [hq₀]
                rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
                have hS_er : ∑ q ∈ R.erase q₀, cw.w q₀ q = S_pair := by
                  have h := Finset.add_sum_erase R (fun q => cw.w q₀ q) hq₀
                  rw [hdiag, zero_add] at h
                  exact h
                rw [hS_er]
              rw [hq0_row, hrest]; ring
            have h2 : ∑ q ∈ R, ∑ q' ∈ R, (cw.w q q' - w1 q q') =
                (∑ q ∈ R, ∑ q' ∈ R, cw.w q q') - (∑ q ∈ R, ∑ q' ∈ R, w1 q q') := by
              simp [Finset.sum_sub_distrib]
            linarith
          have hs_diff : ∑ q ∈ R, s1 q = (∑ q ∈ R, cw.s q) - cw.s q₀ + (1 - α) * S_pair := by
            rw [← Finset.add_sum_erase _ _ hq₀, ← Finset.add_sum_erase R cw.s hq₀]
            have hq0s : s1 q₀ = 0 := by simp [s1]
            have hrest : ∑ q ∈ R.erase q₀, s1 q =
                (∑ q ∈ R.erase q₀, cw.s q) + (1 - α) * S_pair := by
              have ht : ∀ q ∈ R.erase q₀, s1 q = cw.s q + (1 - α) * cw.w q₀ q := by
                intro q hq; simp [s1, (Finset.mem_erase.mp hq).1]
              rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hS_er : ∑ q ∈ R.erase q₀, cw.w q₀ q = S_pair := by
                have h := Finset.add_sum_erase R (fun q => cw.w q₀ q) hq₀
                rw [hdiag, zero_add] at h
                exact h
              rw [hS_er]
            rw [hq0s, hrest]; ring
          have hsq0 : 0 ≤ cw.s q₀ := cw.s_nonneg q₀
          linarith [cw.tot_le]
        let cw1 : CoverWeights adj R B :=
          ⟨w1, s1, hw1_nonneg, hs1_nonneg, hw1_symm, hw1_supp, hcov1, htot1⟩
        have hsub : R.filter (fun q => 1 < cw1.s q + ∑ q' ∈ R, cw1.w q q') ⊆ excess.erase q₀ := by
          intro q hq
          rw [Finset.mem_filter] at hq
          have hne : q ≠ q₀ := by
            intro hEq
            have h1 : cw1.s q + ∑ q' ∈ R, cw1.w q q' = 1 := by rw [hEq]; exact hcov_q₀
            linarith [hq.2]
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨hne, hq.1, ?_⟩
          have h2 := hq.2
          rw [show cw1.s q + ∑ q' ∈ R, cw1.w q q' = cw.s q + ∑ q' ∈ R, cw.w q q' from
            hcov_other q hq.1 hne] at h2
          exact h2
        have hcard : (R.filter (fun q => 1 < cw1.s q + ∑ q' ∈ R, cw1.w q q')).card ≤ k := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hq₀_mem] at h1
          have hpos : 1 ≤ excess.card := Finset.one_le_card.mpr ⟨q₀, hq₀_mem⟩
          have hk_ex : excess.card ≤ k + 1 := hk
          omega
        exact normalize_cover_weights_aux k cw1 hcard

/-! ### 4. Weighted Base Case (Every Vertex in `F₀` Dominates ≤ 2 Vertices of `R`) -/

private lemma double_count_weighted {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (F₀ R : Finset W) (x : W → ℝ) :
    ∑ q ∈ R, ∑ v ∈ closedNbhd H q ∩ F₀, x v =
      ∑ v ∈ F₀, ((closedNbhd H v ∩ R).card : ℝ) * x v := by
  have h1 : ∀ q ∈ R, ∑ v ∈ closedNbhd H q ∩ F₀, x v =
      ∑ v ∈ F₀, if q ∈ closedNbhd H v then x v else 0 := by
    intro q _
    rw [← Finset.sum_filter]
    congr 1; ext v
    simp [Finset.mem_inter, Finset.mem_filter, mem_closedNbhd_comm, and_comm]
  have h2 : ∀ v ∈ F₀, ((closedNbhd H v ∩ R).card : ℝ) * x v =
      ∑ q ∈ R, if q ∈ closedNbhd H v then x v else 0 := by
    intro v _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset : closedNbhd H v ∩ R = R.filter (fun q => q ∈ closedNbhd H v) := by
      ext q; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [hset]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl (fun v hv => (h2 v hv).symm)]

private lemma base_matching_cover_weighted {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (F₀ R : Finset W) (x : W → ℝ)
    (hx_nn : ∀ v ∈ F₀, 0 ≤ x v)
    (hm_pos : 0 < ∑ v ∈ F₀, x v)
    (hR_sub : R ⊆ F₀)
    (hcov : ∀ q ∈ R, 1 ≤ ∑ v ∈ closedNbhd H q ∩ F₀, x v)
    (hmax2 : ∀ v ∈ F₀, (closedNbhd H v ∩ R).card ≤ 2) :
    ∃ D : Finset W, D ⊆ F₀ ∧ Covers H D R ∧
      (D.card : ℝ) ≤ (∑ v ∈ F₀, x v) * coveringG ((R.card : ℝ) / (∑ v ∈ F₀, x v)) := by
  classical
  set m : ℝ := ∑ v ∈ F₀, x v
  have hF_pos : F₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : m = 0 := by simp [m, hemp]
    linarith
  have hc_le2 : (R.card : ℝ) / m ≤ 2 := by
    rw [div_le_iff₀ hm_pos]
    calc (R.card : ℝ)
        = ∑ _q ∈ R, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ R, ∑ v ∈ closedNbhd H q ∩ F₀, x v := Finset.sum_le_sum hcov
      _ = ∑ v ∈ F₀, ((closedNbhd H v ∩ R).card : ℝ) * x v := double_count_weighted H F₀ R x
      _ ≤ ∑ v ∈ F₀, 2 * x v := by
          apply Finset.sum_le_sum; intro v hv
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax2 v hv) (hx_nn v hv)
      _ = 2 * m := by rw [← Finset.mul_sum]
  let adj : W → W → Prop := fun q₁ q₂ =>
    q₁ ≠ q₂ ∧ ∃ v ∈ F₀, q₁ ∈ closedNbhd H v ∧ q₂ ∈ closedNbhd H v
  let w₀ : W → W → ℝ := fun q₁ q₂ =>
    if q₁ = q₂ then 0
    else ∑ v ∈ F₀.filter (fun v => closedNbhd H v ∩ R = {q₁, q₂}), x v
  let s₀ : W → ℝ := fun q =>
    ∑ v ∈ F₀.filter (fun v => closedNbhd H v ∩ R = {q}), x v
  have hcov0 : ∀ q ∈ R, 1 ≤ s₀ q + ∑ q' ∈ R, w₀ q q' := by
    intro q hq
    have hsum_eq : ∑ v ∈ closedNbhd H q ∩ F₀, x v =
        (∑ v ∈ F₀.filter (fun v => closedNbhd H v ∩ R = {q}), x v) +
        ∑ q' ∈ R.erase q, ∑ v ∈ F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'}), x v := by
      have hpart : closedNbhd H q ∩ F₀ =
          F₀.filter (fun v => closedNbhd H v ∩ R = {q}) ∪
          (R.erase q).biUnion (fun q' => F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})) := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_erase]
        constructor
        · rintro ⟨hvq, hvF⟩
          have hqv : q ∈ closedNbhd H v ∩ R := Finset.mem_inter.mpr ⟨mem_closedNbhd_comm.mp hvq, hq⟩
          have hle2 : (closedNbhd H v ∩ R).card ≤ 2 := hmax2 v hvF
          have hge1 : 1 ≤ (closedNbhd H v ∩ R).card := Finset.one_le_card.mpr ⟨q, hqv⟩
          by_cases hc1 : (closedNbhd H v ∩ R).card = 1
          · left
            refine ⟨hvF, ?_⟩
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
            rw [hz] at hqv ⊢
            rw [Finset.mem_singleton.mp hqv]
          · right
            have hc2 : (closedNbhd H v ∩ R).card = 2 := by omega
            have hrem : ((closedNbhd H v ∩ R).erase q).card = 1 := by
              rw [Finset.card_erase_of_mem hqv, hc2]
            obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp hrem
            have hq'_mem : q' ∈ (closedNbhd H v ∩ R).erase q := by rw [hq']; simp
            refine ⟨q', ⟨(Finset.mem_erase.mp hq'_mem).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hq'_mem).2).2⟩, hvF, ?_⟩
            rw [← Finset.insert_erase hqv, hq']
        · rintro (⟨hvF, heq⟩ | ⟨q', ⟨_, _⟩, hvF, heq⟩)
          · have hqv : q ∈ closedNbhd H v ∩ R := by rw [heq]; simp
            exact ⟨mem_closedNbhd_comm.mp (Finset.mem_inter.mp hqv).1, hvF⟩
          · have hqv : q ∈ closedNbhd H v ∩ R := by rw [heq]; simp
            exact ⟨mem_closedNbhd_comm.mp (Finset.mem_inter.mp hqv).1, hvF⟩
      have hd_top : Disjoint (F₀.filter (fun v => closedNbhd H v ∩ R = {q}))
          ((R.erase q).biUnion (fun q' => F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'}))) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_filter] at hv1
        rw [Finset.mem_biUnion] at hv2
        rcases hv2 with ⟨q', hq', hv2⟩
        rw [Finset.mem_filter] at hv2
        have hne : q' ≠ q := (Finset.mem_erase.mp hq').1
        have hcard1 : (closedNbhd H v ∩ R).card = 1 := by rw [hv1.2]; simp
        have hcard2 : (closedNbhd H v ∩ R).card = 2 := by rw [hv2.2, Finset.card_pair hne.symm]
        omega
      have hd_bi : (R.erase q : Set W).PairwiseDisjoint
          (fun q' => F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})) := by
        intro q₁ hq₁ q₂ hq₂ hne12
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_filter] at hv1 hv2
        have heq : ({q, q₁} : Finset W) = {q, q₂} := hv1.2.symm.trans hv2.2
        have hq₁_in : q₁ ∈ ({q, q₂} : Finset W) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁_in
        rcases hq₁_in with h1 | h2
        · exact (Finset.mem_erase.mp hq₁).1 h1
        · exact hne12 h2
      rw [hpart, Finset.sum_union hd_top, Finset.sum_biUnion hd_bi]
    have hsum_w : ∑ q' ∈ R, w₀ q q' =
        ∑ q' ∈ R.erase q, ∑ v ∈ F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'}), x v := by
      rw [← Finset.add_sum_erase _ _ hq]
      have hz : w₀ q q = 0 := by simp [w₀]
      rw [hz, zero_add]
      apply Finset.sum_congr rfl
      intro q' hq'
      have hne : q ≠ q' := (Finset.mem_erase.mp hq').1.symm
      simp [w₀, hne]
    rw [hsum_w]
    change 1 ≤ (∑ v ∈ F₀.filter (fun v => closedNbhd H v ∩ R = {q}), x v) +
      ∑ q' ∈ R.erase q, ∑ v ∈ F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'}), x v
    rw [← hsum_eq]
    exact hcov q hq
  have htot0 : (1 / 2 : ℝ) * (∑ q ∈ R, ∑ q' ∈ R, w₀ q q') + ∑ q ∈ R, s₀ q ≤ m := by
    have hpair_eq : ∑ q ∈ R, ∑ q' ∈ R, w₀ q q' =
        ∑ v ∈ F₀, if (closedNbhd H v ∩ R).card = 2 then 2 * x v else 0 := by
      have h1 : ∀ q ∈ R, ∑ q' ∈ R, w₀ q q' =
          ∑ v ∈ F₀, ∑ q' ∈ R, if q ≠ q' ∧ closedNbhd H v ∩ R = {q, q'} then x v else 0 := by
        intro q _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q' _
        dsimp only [w₀]
        by_cases h : q = q'
        · simp [h]
        · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
          rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hc2 : (closedNbhd H v ∩ R).card = 2
      · simp only [hc2, ↓reduceIte]
        obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc2
        have haR : a ∈ R := (Finset.mem_inter.mp (by rw [heq]; exact Finset.mem_insert_self a {b})).2
        have hbR : b ∈ R := (Finset.mem_inter.mp (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
        have hinner : ∀ q ∈ R,
            (∑ q' ∈ R, if q ≠ q' ∧ closedNbhd H v ∩ R = {q, q'} then x v else 0) =
            if q = a ∨ q = b then x v else 0 := by
          intro q _
          rw [heq]
          by_cases hqa : q = a
          · subst hqa; simp only [true_or, ↓reduceIte]
            rw [Finset.sum_eq_single b]
            · simp [hab]
            · intro q' _ hq'b
              have hnot : ¬ (q ≠ q' ∧ ({q, b} : Finset W) = {q, q'}) := by
                rintro ⟨_, hset⟩
                have hb_in : b ∈ ({q, q'} : Finset W) := by
                  rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
                rcases hb_in with h1 | h2
                · exact hab h1.symm
                · exact hq'b h2.symm
              simp [hnot]
            · intro hnot; exact absurd hbR hnot
          · by_cases hqb : q = b
            · subst hqb; simp only [or_true, ↓reduceIte]
              rw [Finset.sum_eq_single a]
              · simp [hab.symm, Finset.pair_comm]
              · intro q' _ hq'a
                have hnot : ¬ (q ≠ q' ∧ ({a, q} : Finset W) = {q, q'}) := by
                  rintro ⟨_, hset⟩
                  have ha_in : a ∈ ({q, q'} : Finset W) := by
                    rw [← hset]; exact Finset.mem_insert_self a {q}
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
                  rcases ha_in with h1 | h2
                  · exact hab h1
                  · exact hq'a h2.symm
                simp [hnot]
              · intro hnot; exact absurd haR hnot
            · simp only [hqa, hqb, or_self, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro q' _
              have hnot : ¬ (q ≠ q' ∧ ({a, b} : Finset W) = {q, q'}) := by
                rintro ⟨_, hset⟩
                have hq_in : q ∈ ({a, b} : Finset W) := by
                  rw [hset]; exact Finset.mem_insert_self q {q'}
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
                rcases hq_in with h1 | h2
                · exact hqa h1
                · exact hqb h2
              simp [hnot]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : R.filter (fun q => q = a ∨ q = b) = {a, b} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hfilt, Finset.card_pair hab]
        norm_num
      · simp only [hc2, ↓reduceIte]
        apply Finset.sum_eq_zero; intro q _
        apply Finset.sum_eq_zero; intro q' _
        have hnot : ¬ (q ≠ q' ∧ closedNbhd H v ∩ R = {q, q'}) := by
          rintro ⟨hne, hset⟩
          exact hc2 (by rw [hset, Finset.card_pair hne])
        simp [hnot]
    have hsing_eq : ∑ q ∈ R, s₀ q =
        ∑ v ∈ F₀, if (closedNbhd H v ∩ R).card = 1 then x v else 0 := by
      have h1 : ∀ q ∈ R, s₀ q = ∑ v ∈ F₀, if closedNbhd H v ∩ R = {q} then x v else 0 := by
        intro q _; simp only [s₀, Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hc1 : (closedNbhd H v ∩ R).card = 1
      · simp only [hc1, ↓reduceIte]
        obtain ⟨a, heq⟩ := Finset.card_eq_one.mp hc1
        have haR : a ∈ R := (Finset.mem_inter.mp (by rw [heq]; exact Finset.mem_singleton_self a)).2
        rw [Finset.sum_eq_single a]
        · simp [heq]
        · intro q _ hqa
          have hnot : ¬ (closedNbhd H v ∩ R = {q}) := by
            intro hset
            have ha_in : a ∈ ({q} : Finset W) := by
              rw [← hset, heq]; exact Finset.mem_singleton_self a
            exact hqa (Finset.mem_singleton.mp ha_in).symm
          simp [hnot]
        · intro hnot; exact absurd haR hnot
      · simp only [hc1, ↓reduceIte]
        apply Finset.sum_eq_zero; intro q _
        have hnot : ¬ (closedNbhd H v ∩ R = {q}) := by
          intro hset
          exact hc1 (by rw [hset]; simp)
        simp [hnot]
    rw [hpair_eq, hsing_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v hv
    have hxv := hx_nn v hv
    split_ifs with h2 h1
    · omega
    · linarith
    · linarith
    · linarith
  let cw0 : CoverWeights adj R m :=
    { w := w₀
      s := s₀
      w_nonneg := fun a b => by
        dsimp [w₀]; split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun v hv => hx_nn v (Finset.mem_filter.mp hv).1
      s_nonneg := fun a => Finset.sum_nonneg fun v hv => hx_nn v (Finset.mem_filter.mp hv).1
      w_symm := fun a b => by
        dsimp [w₀]
        by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := Ne.symm h
          simp [h, h', Finset.pair_comm]
      w_supp := fun a b hpos => by
        dsimp [w₀] at hpos
        split_ifs at hpos with h
        · linarith
        · have hne : (F₀.filter (fun v => closedNbhd H v ∩ R = {a, b})).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.sum_empty] at hpos
            linarith
          obtain ⟨v, hv⟩ := hne
          rw [Finset.mem_filter] at hv
          have ha : a ∈ closedNbhd H v := (Finset.mem_inter.mp (by rw [hv.2]; simp)).1
          have hb : b ∈ closedNbhd H v := (Finset.mem_inter.mp (by rw [hv.2]; simp)).1
          exact ⟨h, h, v, hv.1, ha, hb⟩
      cov_ge := hcov0
      tot_le := htot0 }
  obtain ⟨cw, hcw_eq⟩ := normalize_cover_weights_aux R.card cw0 (Finset.card_filter_le _ _)
  have hdeg1 : ∀ q ∈ R, ∑ q' ∈ R, cw.w q q' ≤ 1 := by
    intro q hq
    have h1 := hcw_eq q hq
    linarith [cw.s_nonneg q]
  have hpair_lb : 2 * ((R.card : ℝ) - m) ≤ ∑ q ∈ R, ∑ q' ∈ R, cw.w q q' := by
    have hsum1 : ∑ q ∈ R, cw.s q + ∑ q ∈ R, ∑ q' ∈ R, cw.w q q' = (R.card : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hcw_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [cw.tot_le]
  obtain ⟨M, hM, hM_lb⟩ := exists_matching_ge_two_thirds_weight adj R cw.w
    cw.w_nonneg cw.w_symm cw.w_supp hdeg1
  have hex_dom : ∀ e ∈ M, ∃ v ∈ F₀, ∀ q ∈ e, q ∈ closedNbhd H v := by
    intro e he
    rcases hM.1 e he with ⟨a, _, b, _, _, ⟨_, v, hvF, hva, hvb⟩, rfl⟩
    refine ⟨v, hvF, fun q hq => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  let d₀ : W := hF_pos.choose
  let pick : Finset W → W := fun e =>
    if h : e ∈ M then Classical.choose (hex_dom e h) else d₀
  let D : Finset W := M.image pick ∪ (R \ M.biUnion id)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · rcases Finset.mem_image.mp hz1 with ⟨e, he, rfl⟩
      simp only [pick, he, ↓reduceDIte]
      exact (Classical.choose_spec (hex_dom e he)).1
    · exact hR_sub (Finset.mem_sdiff.mp hz2).1
  · intro q hq
    by_cases hqm : q ∈ M.biUnion id
    · rcases Finset.mem_biUnion.mp hqm with ⟨e, he, hqe⟩
      refine mem_closedNbhdSet.mpr ⟨pick e, Finset.mem_union_left _ (Finset.mem_image_of_mem pick he), ?_⟩
      simp only [pick, he, ↓reduceDIte]
      exact (Classical.choose_spec (hex_dom e he)).2 q hqe
    · exact mem_closedNbhdSet.mpr ⟨q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, hqm⟩),
        self_mem_closedNbhd H q⟩
  · have hD_card : (D.card : ℝ) ≤ (R.card : ℝ) - (M.card : ℝ) := by
      have h1 : D.card ≤ (M.image pick).card + (R \ M.biUnion id).card := Finset.card_union_le _ _
      have h2 : (M.image pick).card ≤ M.card := Finset.card_image_le
      have h3 : (R \ M.biUnion id).card = R.card - 2 * M.card := by
        rw [Finset.card_sdiff_of_subset (biUnion_matching_subset hM), card_biUnion_matching hM]
      have h2M_le : 2 * M.card ≤ R.card := by
        have := Finset.card_le_card (biUnion_matching_subset hM)
        rwa [card_biUnion_matching hM] at this
      have hnat : D.card + M.card ≤ R.card := by omega
      have hreal : (D.card : ℝ) + (M.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hM_max : (2 / 3 : ℝ) * max 0 ((R.card : ℝ) - m) ≤ (M.card : ℝ) := by
      by_cases hneg : (R.card : ℝ) - m ≤ 0
      · rw [max_eq_left hneg, mul_zero]; exact Nat.cast_nonneg _
      · push Not at hneg
        rw [max_eq_right (le_of_lt hneg)]
        linarith
    have hG_eq : m * coveringG ((R.card : ℝ) / m) =
        (R.card : ℝ) - (2 / 3 : ℝ) * max 0 ((R.card : ℝ) - m) := by
      rw [coveringG_eq_le_two (by positivity) hc_le2]
      have hmax_mul : m * max 0 ((R.card : ℝ) / m - 1) = max 0 ((R.card : ℝ) - m) := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hm_pos), mul_zero]
        congr 1
        field_simp [ne_of_gt hm_pos]
      have hlin : m * ((R.card : ℝ) / m) = (R.card : ℝ) := by
        field_simp [ne_of_gt hm_pos]
      linarith
    linarith

/-! ### 5. Main Regularity-Free Cover Lemma and Corollaries -/

private lemma concave_greedy_weighted_aux {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (F₀ : Finset W) (x : W → ℝ)
    (hx_nn : ∀ v ∈ F₀, 0 ≤ x v)
    (hm_pos : 0 < ∑ v ∈ F₀, x v) :
    ∀ k : ℕ, ∀ R : Finset W,
      R.card ≤ k →
      R ⊆ F₀ →
      (∀ q ∈ R, 1 ≤ ∑ v ∈ closedNbhd H q ∩ F₀, x v) →
      ∃ D : Finset W, D ⊆ F₀ ∧ Covers H D R ∧
        (D.card : ℝ) ≤ (∑ v ∈ F₀, x v) * coveringG ((R.card : ℝ) / (∑ v ∈ F₀, x v))
  | 0, R, hk, _, _ => by
    have hR : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hR
    exact ⟨∅, Finset.empty_subset _, by simp [Covers], by simp [coveringG_zero]⟩
  | k + 1, R, hk, hR_sub, hcov => by
    classical
    set m : ℝ := ∑ v ∈ F₀, x v
    have hF_pos : F₀.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : m = 0 := by simp [m, hemp]
      linarith
    by_cases hmax2 : ∀ v ∈ F₀, (closedNbhd H v ∩ R).card ≤ 2
    · exact base_matching_cover_weighted H F₀ R x hx_nn hm_pos hR_sub hcov hmax2
    · obtain ⟨vstar, hvstar_F, hvstar_max⟩ :=
        Finset.exists_max_image F₀ (fun v => (closedNbhd H v ∩ R).card) hF_pos
      set h : ℕ := (closedNbhd H vstar ∩ R).card
      have hh3 : 3 ≤ h := by
        push Not at hmax2
        rcases hmax2 with ⟨v, hvF, hv3⟩
        have hle := hvstar_max v hvF
        omega
      have hR_le_hm : (R.card : ℝ) ≤ (h : ℝ) * m := by
        calc (R.card : ℝ)
            = ∑ _q ∈ R, (1 : ℝ) := by simp
          _ ≤ ∑ q ∈ R, ∑ v ∈ closedNbhd H q ∩ F₀, x v := Finset.sum_le_sum hcov
          _ = ∑ v ∈ F₀, ((closedNbhd H v ∩ R).card : ℝ) * x v := double_count_weighted H F₀ R x
          _ ≤ ∑ v ∈ F₀, (h : ℝ) * x v := by
              apply Finset.sum_le_sum; intro v hv
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hvstar_max v hv) (hx_nn v hv)
          _ = (h : ℝ) * m := by rw [← Finset.mul_sum]
      let R' : Finset W := R \ closedNbhd H vstar
      have hR'_card : R'.card + h = R.card := by
        have hsub : closedNbhd H vstar ∩ R ⊆ R := Finset.inter_subset_right
        have hsdiff : R \ (closedNbhd H vstar ∩ R) = R' := by
          ext z; simp [R', Finset.mem_sdiff]
        rw [← hsdiff, Finset.card_sdiff_add_card_eq_card hsub]
      have hR'_le_k : R'.card ≤ k := by omega
      have hR'_sub : R' ⊆ F₀ := Finset.sdiff_subset.trans hR_sub
      have hR'_cov : ∀ q ∈ R', 1 ≤ ∑ v ∈ closedNbhd H q ∩ F₀, x v :=
        fun q hq => hcov q (Finset.mem_sdiff.mp hq).1
      obtain ⟨D', hD'_sub, hD'_cov, hD'_card⟩ :=
        concave_greedy_weighted_aux H F₀ x hx_nn hm_pos k R' hR'_le_k hR'_sub hR'_cov
      refine ⟨insert vstar D', Finset.insert_subset hvstar_F hD'_sub, ?_, ?_⟩
      · intro q hq
        by_cases hqv : q ∈ closedNbhd H vstar
        · exact mem_closedNbhdSet.mpr ⟨vstar, Finset.mem_insert_self _ _, hqv⟩
        · have hcov' := hD'_cov (Finset.mem_sdiff.mpr ⟨hq, hqv⟩)
          rcases mem_closedNbhdSet.mp hcov' with ⟨u, huD', hqu⟩
          exact mem_closedNbhdSet.mpr ⟨u, Finset.mem_insert_of_mem huD', hqu⟩
      · have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
        set c : ℝ := (R.card : ℝ) / m
        set a : ℝ := (R'.card : ℝ) / m
        have hch : c ≤ (h : ℝ) := (div_le_iff₀ hm_pos).mpr hR_le_hm
        have hac : a ≤ c := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
          exact_mod_cast (show R'.card ≤ R.card by omega)
        have hstep := coveringG_sub_ge_mul_inv (by positivity) hac hh3 hch
        have hca : (c - a) / (h : ℝ) = 1 / m := by
          have hR_eq : (R.card : ℝ) - (R'.card : ℝ) = (h : ℝ) := by
            have : (R'.card : ℝ) + (h : ℝ) = (R.card : ℝ) := by exact_mod_cast hR'_card
            linarith
          have h1 : c - a = (h : ℝ) / m := by
            dsimp [c, a]; rw [← sub_div, hR_eq]
          rw [h1]
          field_simp [ne_of_gt hh_pos, ne_of_gt hm_pos]
        have hG_inc : 1 ≤ m * (coveringG c - coveringG a) := by
          rw [hca] at hstep
          have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hm_pos)
          have hcancel : m * (1 / m) = 1 := by field_simp [ne_of_gt hm_pos]
          linarith
        have hcard_ins : ((insert vstar D').card : ℝ) ≤ (D'.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le vstar D'
        linarith

/-- **Regularity-Free Cover Lemma (arbitrary fractional cover on any finite graph):**
Let $H$ be any finite simple graph, $R \subseteq V(H)$, and $x : V(H) \to \mathbb{R}_{\ge 0}$
with $m = \sum_{v \in V(H)} x(v) > 0$ such that $\sum_{v \in N_H[q]} x(v) \ge 1$ for every $q \in R$.
Then there exists $D \subseteq V(H)$ covering $R$ with $|D| \le m\,G(|R|/m)$. -/
theorem regularity_free_cover_lemma {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (R : Finset W) (x : W → ℝ)
    (hx_nn : ∀ v : W, 0 ≤ x v)
    (hm_pos : 0 < ∑ v : W, x v)
    (hcov : ∀ q ∈ R, 1 ≤ ∑ v ∈ closedNbhd H q, x v) :
    ∃ D : Finset W, Covers H D R ∧
      (D.card : ℝ) ≤ (∑ v : W, x v) * coveringG ((R.card : ℝ) / (∑ v : W, x v)) := by
  have hcov' : ∀ q ∈ R, 1 ≤ ∑ v ∈ closedNbhd H q ∩ Finset.univ, x v := by
    intro q hq
    simpa [Finset.inter_univ] using hcov q hq
  obtain ⟨D, _, hD_cov, hD_card⟩ :=
    concave_greedy_weighted_aux H Finset.univ x (fun v _ => hx_nn v) hm_pos R.card R le_rfl
      (Finset.subset_univ R) hcov'
  exact ⟨D, hD_cov, hD_card⟩

/-- **Partial-Cover Corollary of the Regularity-Free Cover Lemma:**
For any fractional dominating function $x$ of $H$ with total weight $\Gamma = \sum_v x(v) > 0$
and any subset $T \subseteq V(H)$,
$$\gamma(H) \le |T| + \Gamma \, G\!\left(\frac{|R_H(T)|}{\Gamma}\right).$$ -/
theorem domNum_le_add_coveringG {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {x : W → ℝ} (hx : IsFracDomReal H x)
    (hΓ_pos : 0 < ∑ v : W, x v) (T : Finset W) :
    (domNum H : ℝ) ≤ (T.card : ℝ) +
      (∑ v : W, x v) * coveringG (((missedSet H T).card : ℝ) / (∑ v : W, x v)) := by
  obtain ⟨D, hD_cov, hD_card⟩ :=
    regularity_free_cover_lemma H (missedSet H T) x hx.1 hΓ_pos (fun q _ => hx.2 q)
  have hTD : IsDomSet H (T ∪ D) := by
    intro v _
    by_cases hv : v ∈ closedNbhdSet H T
    · exact closedNbhdSet_mono Finset.subset_union_left hv
    · have hvM : v ∈ missedSet H T := mem_missedSet.mpr hv
      exact closedNbhdSet_mono Finset.subset_union_right (hD_cov hvM)
  have hγ : (domNum H : ℝ) ≤ (T.card : ℝ) + (D.card : ℝ) := by
    exact_mod_cast (domNum_le_card hTD).trans (Finset.card_union_le T D)
  linarith

/-- **Global Domination Bound for Any Fractional Dominating Function:**
If $x$ fractionally dominates $H$ with mass $\Gamma = \sum_v x(v) > 0$, then
$\gamma(H) \le \Gamma \, G(|V(H)|/\Gamma)$. -/
theorem domNum_le_coveringG_of_fracDom {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {x : W → ℝ} (hx : IsFracDomReal H x)
    (hΓ_pos : 0 < ∑ v : W, x v) :
    (domNum H : ℝ) ≤ (∑ v : W, x v) * coveringG ((Fintype.card W : ℝ) / (∑ v : W, x v)) := by
  have h := domNum_le_add_coveringG H hx hΓ_pos ∅
  simpa [missedSet_empty] using h

/-- **Uniform-Degree Concave Greedy--Fractional-Matching Cover Lemma:**
Specialization to $x \equiv 1/N$ on $F_0 = V(H) \setminus X$. -/
theorem concave_greedy_matching_cover {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {N : ℕ} (hN : 1 ≤ N)
    (X R : Finset W)
    (hF_pos : (Finset.univ \ X).Nonempty)
    (hdeg : ∀ q ∈ R, N ≤ (closedNbhd H q).card)
    (hdisj : ∀ q ∈ R, Disjoint (closedNbhd H q) X) :
    ∃ D : Finset W, D ⊆ Finset.univ \ X ∧ Covers H D R ∧
      (D.card : ℝ) ≤ ((Finset.univ \ X).card : ℝ) / (N : ℝ) *
        coveringG ((R.card : ℝ) * (N : ℝ) / ((Finset.univ \ X).card : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hF_card_pos : (0 : ℝ) < ((Finset.univ \ X).card : ℝ) := by exact_mod_cast hF_pos.card_pos
  have hR_sub : R ⊆ Finset.univ \ X := by
    intro q hq
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, ?_⟩
    exact Finset.disjoint_left.mp (hdisj q hq) (self_mem_closedNbhd H q)
  let x : W → ℝ := fun _ => 1 / (N : ℝ)
  have hsum : ∑ v ∈ Finset.univ \ X, x v = ((Finset.univ \ X).card : ℝ) / (N : ℝ) := by
    simp [x, div_eq_mul_inv]
  have hm_pos : 0 < ∑ v ∈ Finset.univ \ X, x v := by rw [hsum]; positivity
  have hcov : ∀ q ∈ R, 1 ≤ ∑ v ∈ closedNbhd H q ∩ (Finset.univ \ X), x v := by
    intro q hq
    have heq : closedNbhd H q ∩ (Finset.univ \ X) = closedNbhd H q := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hv
      exact Finset.disjoint_left.mp (hdisj q hq) hv
    rw [heq]
    simp only [x, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [one_le_div hN_pos]
    exact_mod_cast hdeg q hq
  obtain ⟨D, hD_sub, hD_cov, hD_card⟩ :=
    concave_greedy_weighted_aux H (Finset.univ \ X) x (fun _ _ => by dsimp [x]; positivity)
      hm_pos R.card R le_rfl hR_sub hcov
  rw [hsum] at hD_card
  have harg : (R.card : ℝ) / (((Finset.univ \ X).card : ℝ) / (N : ℝ)) =
      (R.card : ℝ) * (N : ℝ) / ((Finset.univ \ X).card : ℝ) := by
    field_simp [ne_of_gt hN_pos, ne_of_gt hF_card_pos]
  rw [harg] at hD_card
  exact ⟨D, hD_sub, hD_cov, hD_card⟩

/-- **Global Uniform-Degree Domination Corollary:**
If every vertex of $H$ has $|N_H[q]| \ge N \ge 1$, then $\gamma(H) \le \frac{n}{N} G(N)$. -/
theorem domNum_le_coveringG {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    [Nonempty W] {N : ℕ} (hN : 1 ≤ N)
    (hdeg : ∀ q : W, N ≤ (closedNbhd H q).card) :
    (domNum H : ℝ) ≤ (Fintype.card W : ℝ) / (N : ℝ) * coveringG (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hx : IsFracDomReal H (fun _ => 1 / (N : ℝ)) := by
    refine ⟨fun _ => by positivity, fun q => ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [one_le_div hN_pos]
    exact_mod_cast hdeg q
  have hsum : ∑ _v : W, (1 / (N : ℝ)) = (Fintype.card W : ℝ) / (N : ℝ) := by
    simp [div_eq_mul_inv]
  have h := domNum_le_coveringG_of_fracDom H hx (by rw [hsum]; positivity)
  rw [hsum] at h
  have harg : (Fintype.card W : ℝ) / ((Fintype.card W : ℝ) / (N : ℝ)) = (N : ℝ) := by
    field_simp [ne_of_gt hN_pos, ne_of_gt hn_pos]
  rwa [harg] at h

end DominationProducts
