module

public import BHK2.Defs
public import BHK2.RegularLargeP
public import Mathlib.Tactic

/-!
# Concave Greedy–Fractional-Matching Cover Lemma

Formalizes the complete proof of the Concave Greedy–Fractional-Matching Cover Lemma for every finite simple graph $H$:
if $X \subseteq V(H)$ leaves $F_0 := V(H) \setminus X \neq \emptyset$, and $R \subseteq V(H)$
satisfies $|N_H[q]| \ge N \ge 1$ and $N_H[q] \cap X = \emptyset$ for all $q \in R$, then there
exists a dominating set $D \subseteq V(H) \setminus X$ of $R$ with
$$
  |D| \le \frac{|F_0|}{N} \, G\!\left(\frac{|R| N}{|F_0|}\right),
$$
where $G$ is the concave piecewise-linear covering function (`BHK2.coveringG`) with slopes
$1, \frac{1}{3}, \frac{1}{3}, \frac{1}{4}, \frac{1}{5}, \dots$

Key components (zero `sorry`, standard axioms only):
1. Piecewise-linear increment lower bound for `coveringG` (`coveringG_sub_ge_mul_inv`) and exact
   formula on $[0, 2]$ (`coveringG_eq_le_two`).
2. Elementary maximum-matching proof of the $2/3$ fractional-matching bound
   (`exists_matching_ge_two_thirds_weight`): for any symmetric fractional matching $w$ on $R$,
   a maximum integral matching $M$ satisfies $|M| \ge \frac{1}{3} \sum_{x, y \in R} w(x, y) = \frac{2}{3} W_2$.
3. Finite-induction pair-and-singleton weight normalization (`exists_normalized_cover_weights`)
   producing a fractional matching of weight $W_2 \ge |R| - |F_0|/N$ when every vertex in $F_0$
   dominates at most $2$ vertices of $R$.
4. Full greedy $\ge 3$-peeling + $2/3$-matching theorem (`concave_greedy_matching_cover`) and its
   global domination corollary (`domNum_le_coveringG`, giving $P = N\gamma(H)/n \le G(N) \le 1 + \ln N$).
-/

@[expose] public section

namespace BHK2

open Finset

/-! ### 1. Analytic Properties of `coveringG` -/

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
satisfying $\frac{1}{3} \sum_{x \in R} \sum_{y \in R} w(x, y) \le |M|$ (equivalently $|M| \ge \frac{2}{3} W_2$). -/
theorem exists_matching_ge_two_thirds_weight {W : Type*} [DecidableEq W]
    (adj : W → W → Prop) (R : Finset W) (w : W → W → ℝ)
    (hnonneg : ∀ x y, 0 ≤ w x y)
    (hsymm : ∀ x y, w x y = w y x)
    (hsupp : ∀ x y, 0 < w x y → x ≠ y ∧ adj x y)
    (hdeg1 : ∀ x ∈ R, ∑ y ∈ R, w x y ≤ 1) :
    ∃ M : Finset (Finset W), IsMatchingOn adj R M ∧
      (1 / 3 : ℝ) * (∑ x ∈ R, ∑ y ∈ R, w x y) ≤ (M.card : ℝ) := by
  classical
  -- Choose a maximum-cardinality matching M in R.powerset.powerset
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
  -- Helper: no edge between two vertices in U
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
  -- Helper: swapping edge e = {a, b} ∈ M with {a, u1}, {b, u2} for distinct u1, u2 ∈ U fails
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
  -- Per-edge bound: for every e ∈ M, ∑ x ∈ e, ∑ u ∈ U, w x u ≤ 1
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
  -- Sum over M: E_MU ≤ |M|
  have hEMU : ∑ x ∈ VM, ∑ u ∈ U, w x u ≤ (M.card : ℝ) := by
    rw [show VM = M.biUnion id from rfl,
        Finset.sum_biUnion (fun e₁ he₁ e₂ he₂ hne => hM.2 he₁ he₂ hne)]
    calc ∑ e ∈ M, ∑ x ∈ id e, ∑ u ∈ U, w x u
        ≤ ∑ _e ∈ M, (1 : ℝ) := Finset.sum_le_sum hedge_le_one
      _ = (M.card : ℝ) := by simp
  -- Sum over VM × R: E_MM + E_MU ≤ 2 |M|
  have hEMR : ∑ x ∈ VM, ∑ y ∈ R, w x y ≤ 2 * (M.card : ℝ) := by
    calc ∑ x ∈ VM, ∑ y ∈ R, w x y
        ≤ ∑ _x ∈ VM, (1 : ℝ) := Finset.sum_le_sum (fun x hx => hdeg1 x (hVM_sub hx))
      _ = (VM.card : ℝ) := by simp
      _ = 2 * (M.card : ℝ) := by rw [card_biUnion_matching hM]; push_cast; ring
  -- Total double sum: R = VM ⊔ U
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
      -- Case 1: Excess can be absorbed purely by reducing s(q₀)
      by_cases hcase : S_pair ≤ 1
      · let s1 : W → ℝ := fun x => if x = q₀ then 1 - S_pair else cw.s x
        have hs1_nonneg : ∀ x, 0 ≤ s1 x := by
          intro x; dsimp [s1]; split_ifs
          · linarith
          · exact cw.s_nonneg x
        have hs1_le : s1 q₀ ≤ cw.s q₀ := by simp [s1]; linarith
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
      · -- Case 2: S_pair > 1; set s(q₀) = 0, scale edges at q₀ by α = 1 / S_pair, shift (1 - α) w(q₀, q') to s(q')
        push Not at hcase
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
        -- Total weight strictly decreases by s(q₀) ≥ 0 (pair drop equals singleton gain!)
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

/-! ### 4. Base Case (Every Outside Vertex Dominates ≤ 2 Columns of `R`) -/

private lemma base_matching_cover {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {N : ℕ} (hN : 1 ≤ N)
    (F₀ R : Finset W)
    (hF_pos : F₀.Nonempty)
    (hR_sub : R ⊆ F₀)
    (hdeg : ∀ q ∈ R, N ≤ (closedNbhd H q ∩ F₀).card)
    (hmax2 : ∀ v ∈ F₀, (closedNbhd H v ∩ R).card ≤ 2) :
    ∃ D : Finset W, D ⊆ F₀ ∧ Covers H D R ∧
      (D.card : ℝ) ≤ (F₀.card : ℝ) / (N : ℝ) *
        coveringG ((R.card : ℝ) * (N : ℝ) / (F₀.card : ℝ)) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hF_card_pos : (0 : ℝ) < (F₀.card : ℝ) := by exact_mod_cast hF_pos.card_pos
  -- Double counting gives |R| * N ≤ 2 * |F₀|, so c = |R| * N / |F₀| ≤ 2
  have hdouble : ∑ q ∈ R, (closedNbhd H q ∩ F₀).card = ∑ v ∈ F₀, (closedNbhd H v ∩ R).card := by
    simp only [Finset.card_eq_sum_ones]
    have h1 : ∀ q ∈ R, ∑ v ∈ closedNbhd H q ∩ F₀, (1 : ℕ) =
        ∑ v ∈ F₀, if q ∈ closedNbhd H v then 1 else 0 := by
      intro q _
      rw [← Finset.sum_filter]
      congr 1; ext v
      simp [Finset.mem_inter, Finset.mem_filter, mem_closedNbhd_comm, and_comm]
    have h2 : ∀ v ∈ F₀, ∑ q ∈ closedNbhd H v ∩ R, (1 : ℕ) =
        ∑ q ∈ R, if q ∈ closedNbhd H v then 1 else 0 := by
      intro v _
      rw [← Finset.sum_filter]
      congr 1; ext q
      simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hc_le2_nat : R.card * N ≤ 2 * F₀.card := by
    calc R.card * N
        = ∑ _q ∈ R, N := by simp
      _ ≤ ∑ q ∈ R, (closedNbhd H q ∩ F₀).card := Finset.sum_le_sum hdeg
      _ = ∑ v ∈ F₀, (closedNbhd H v ∩ R).card := hdouble
      _ ≤ ∑ _v ∈ F₀, 2 := Finset.sum_le_sum hmax2
      _ = 2 * F₀.card := by simp [mul_comm]
  have hc_le2 : (R.card : ℝ) * (N : ℝ) / (F₀.card : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hF_card_pos]
    exact_mod_cast hc_le2_nat
  -- Define pair adjacency: q₁ ≠ q₂ dominated jointly by some v ∈ F₀
  let adj : W → W → Prop := fun q₁ q₂ =>
    q₁ ≠ q₂ ∧ ∃ v ∈ F₀, q₁ ∈ closedNbhd H v ∧ q₂ ∈ closedNbhd H v
  -- Initial cover weights (w₀, s₀)
  let w₀ : W → W → ℝ := fun q₁ q₂ =>
    if q₁ = q₂ then 0
    else ((F₀.filter (fun v => closedNbhd H v ∩ R = {q₁, q₂})).card : ℝ) / (N : ℝ)
  let s₀ : W → ℝ := fun q =>
    ((F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card : ℝ) / (N : ℝ)
  -- Every v ∈ F₀ with q ∈ closedNbhd H v ∩ R has closedNbhd H v ∩ R equal to {q} or {q, q'} for a unique q' ∈ R \ {q}
  have hcov0 : ∀ q ∈ R, 1 ≤ s₀ q + ∑ q' ∈ R, w₀ q q' := by
    intro q hq
    have hcard_eq : (closedNbhd H q ∩ F₀).card =
        (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card +
        ∑ q' ∈ R.erase q, (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card := by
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
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
            rw [hx] at hqv ⊢
            rw [Finset.mem_singleton.mp hqv]
          · right
            have hc2 : (closedNbhd H v ∩ R).card = 2 := by omega
            have hrem : ((closedNbhd H v ∩ R).erase q).card = 1 := by
              rw [Finset.card_erase_of_mem hqv, hc2]
            obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp hrem
            have hq'_mem : q' ∈ (closedNbhd H v ∩ R).erase q := by rw [hq']; simp
            refine ⟨q', ⟨(Finset.mem_erase.mp hq'_mem).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hq'_mem).2).2⟩, hvF, ?_⟩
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
      rw [hpart, Finset.card_union_of_disjoint hd_top, Finset.card_biUnion hd_bi]
    have hsum_w : ∑ q' ∈ R, w₀ q q' =
        (∑ q' ∈ R.erase q, (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card : ℝ) / (N : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hq]
      have hz : w₀ q q = 0 := by simp [w₀]
      rw [hz, zero_add]
      have ht : ∀ q' ∈ R.erase q, w₀ q q' =
          ((F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card : ℝ) / (N : ℝ) := by
        intro q' hq'
        have hne : q ≠ q' := (Finset.mem_erase.mp hq').1.symm
        simp [w₀, hne]
      rw [Finset.sum_congr rfl ht, ← Finset.sum_div]
    rw [hsum_w, show s₀ q = ((F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card : ℝ) / (N : ℝ) from rfl,
        ← add_div, one_le_div hN_pos]
    have hdeg_r : (N : ℝ) ≤ ((closedNbhd H q ∩ F₀).card : ℝ) := by exact_mod_cast hdeg q hq
    rw [hcard_eq] at hdeg_r
    push_cast at hdeg_r
    exact hdeg_r
  -- Total initial weight ≤ |F₀| / N
  have htot0 : (1 / 2 : ℝ) * (∑ q ∈ R, ∑ q' ∈ R, w₀ q q') + ∑ q ∈ R, s₀ q ≤ (F₀.card : ℝ) / (N : ℝ) := by
    -- Express both sums as sums over v ∈ F₀
    have hpair_eq : ∑ q ∈ R, ∑ q' ∈ R,
        (if q = q' then 0 else (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card) =
        ∑ v ∈ F₀, if (closedNbhd H v ∩ R).card = 2 then 2 else 0 := by
      have h1 : ∀ q ∈ R, ∑ q' ∈ R,
          (if q = q' then 0 else (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card) =
          ∑ v ∈ F₀, ∑ q' ∈ R, if q ≠ q' ∧ closedNbhd H v ∩ R = {q, q'} then 1 else 0 := by
        intro q _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q' _
        by_cases h : q = q'
        · simp [h]
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro v _
          simp [h]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hc2 : (closedNbhd H v ∩ R).card = 2
      · simp only [hc2, ↓reduceIte]
        obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc2
        have haR : a ∈ R := (Finset.mem_inter.mp (by rw [heq]; exact Finset.mem_insert_self a {b})).2
        have hbR : b ∈ R := (Finset.mem_inter.mp (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
        have hinner : ∀ q ∈ R,
            (∑ q' ∈ R, if q ≠ q' ∧ closedNbhd H v ∩ R = {q, q'} then 1 else 0) =
            if q = a ∨ q = b then 1 else 0 := by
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
        rw [Finset.sum_congr rfl hinner, ← Finset.card_filter]
        have hfilt : R.filter (fun q => q = a ∨ q = b) = {a, b} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hfilt, Finset.card_pair hab]
      · simp only [hc2, ↓reduceIte]
        apply Finset.sum_eq_zero; intro q _
        apply Finset.sum_eq_zero; intro q' _
        have hnot : ¬ (q ≠ q' ∧ closedNbhd H v ∩ R = {q, q'}) := by
          rintro ⟨hne, hset⟩
          exact hc2 (by rw [hset, Finset.card_pair hne])
        simp [hnot]
    have hsing_eq : ∑ q ∈ R, (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card =
        ∑ v ∈ F₀, if (closedNbhd H v ∩ R).card = 1 then 1 else 0 := by
      have h1 : ∀ q ∈ R, (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card =
          ∑ v ∈ F₀, if closedNbhd H v ∩ R = {q} then 1 else 0 := by
        intro q _; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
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
    have hcomb_nat : (∑ q ∈ R, ∑ q' ∈ R,
        (if q = q' then 0 else (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card)) +
        2 * (∑ q ∈ R, (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card) ≤ 2 * F₀.card := by
      rw [hpair_eq, hsing_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc ∑ v ∈ F₀, ((if (closedNbhd H v ∩ R).card = 2 then 2 else 0) +
              2 * (if (closedNbhd H v ∩ R).card = 1 then 1 else 0))
          ≤ ∑ _v ∈ F₀, 2 := by
            apply Finset.sum_le_sum; intro v _
            split_ifs with h2 h1 <;> omega
        _ = 2 * F₀.card := by simp [mul_comm]
    have hw_sum : ∑ q ∈ R, ∑ q' ∈ R, w₀ q q' =
        ((∑ q ∈ R, ∑ q' ∈ R,
          if q = q' then 0 else (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card : ℕ) : ℝ) / (N : ℝ) := by
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro q' _
      dsimp [w₀]; split_ifs <;> simp
    have hs_sum : ∑ q ∈ R, s₀ q =
        ((∑ q ∈ R, (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card : ℕ) : ℝ) / (N : ℝ) := by
      push_cast
      rw [Finset.sum_div]
    rw [hw_sum, hs_sum]
    have hcomb_r : ((∑ q ∈ R, ∑ q' ∈ R,
        if q = q' then 0 else (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card : ℕ) : ℝ) +
        2 * ((∑ q ∈ R, (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card : ℕ) : ℝ) ≤ 2 * (F₀.card : ℝ) := by
      exact_mod_cast hcomb_nat
    have hdiv : ((∑ q ∈ R, ∑ q' ∈ R,
        if q = q' then 0 else (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card : ℕ) : ℝ) / (2 * (N : ℝ)) +
        ((∑ q ∈ R, (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card : ℕ) : ℝ) / (N : ℝ) ≤ (F₀.card : ℝ) / (N : ℝ) := by
      rw [show (F₀.card : ℝ) / (N : ℝ) = (2 * (F₀.card : ℝ)) / (2 * (N : ℝ)) by field_simp [ne_of_gt hN_pos]]
      rw [show ((∑ q ∈ R, (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card : ℕ) : ℝ) / (N : ℝ) =
          (2 * ((∑ q ∈ R, (F₀.filter (fun v => closedNbhd H v ∩ R = {q})).card : ℕ) : ℝ)) / (2 * (N : ℝ)) by
            field_simp [ne_of_gt hN_pos]]
      rw [← add_div]
      exact div_le_div_of_nonneg_right hcomb_r (by positivity)
    have hhalf : (1 / 2 : ℝ) * (((∑ q ∈ R, ∑ q' ∈ R,
        if q = q' then 0 else (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card : ℕ) : ℝ) / (N : ℝ)) =
        ((∑ q ∈ R, ∑ q' ∈ R,
        if q = q' then 0 else (F₀.filter (fun v => closedNbhd H v ∩ R = {q, q'})).card : ℕ) : ℝ) / (2 * (N : ℝ)) := by
      ring
    linarith
  -- Package into CoverWeights and normalize
  let cw0 : CoverWeights adj R ((F₀.card : ℝ) / (N : ℝ)) :=
    { w := w₀
      s := s₀
      w_nonneg := fun x y => by dsimp [w₀]; split_ifs <;> positivity
      s_nonneg := fun x => by dsimp [s₀]; positivity
      w_symm := fun x y => by
        dsimp [w₀]
        by_cases h : x = y
        · subst h; simp
        · have h' : y ≠ x := Ne.symm h
          simp [h, h', Finset.pair_comm]
      w_supp := fun x y hpos => by
        dsimp [w₀] at hpos
        split_ifs at hpos with h
        · linarith
        · have hcard_pos : 0 < (F₀.filter (fun v => closedNbhd H v ∩ R = {x, y})).card := by
            by_contra hle; push Not at hle
            have hz : (F₀.filter (fun v => closedNbhd H v ∩ R = {x, y})).card = 0 := by omega
            rw [hz] at hpos; simp at hpos
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_pos
          rw [Finset.mem_filter] at hv
          have hx : x ∈ closedNbhd H v := (Finset.mem_inter.mp (by rw [hv.2]; simp)).1
          have hy : y ∈ closedNbhd H v := (Finset.mem_inter.mp (by rw [hv.2]; simp)).1
          exact ⟨h, h, v, hv.1, hx, hy⟩
      cov_ge := hcov0
      tot_le := htot0 }
  obtain ⟨cw, hcw_eq⟩ := normalize_cover_weights_aux R.card cw0 (Finset.card_filter_le _ _)
  -- Extract fractional matching degree ≤ 1 and lower bound on pair weight
  have hdeg1 : ∀ q ∈ R, ∑ q' ∈ R, cw.w q q' ≤ 1 := by
    intro q hq
    have h1 := hcw_eq q hq
    linarith [cw.s_nonneg q]
  have hpair_lb : 2 * ((R.card : ℝ) - (F₀.card : ℝ) / (N : ℝ)) ≤ ∑ q ∈ R, ∑ q' ∈ R, cw.w q q' := by
    have hsum1 : ∑ q ∈ R, cw.s q + ∑ q ∈ R, ∑ q' ∈ R, cw.w q q' = (R.card : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hcw_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [cw.tot_le]
  -- Apply the 2/3 matching theorem
  obtain ⟨M, hM, hM_lb⟩ := exists_matching_ge_two_thirds_weight adj R cw.w
    cw.w_nonneg cw.w_symm cw.w_supp hdeg1
  -- Build D ⊆ F₀ covering R with |D| ≤ |R| - |M|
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
  · -- D ⊆ F₀
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨e, he, rfl⟩
      simp only [pick, he, ↓reduceDIte]
      exact (Classical.choose_spec (hex_dom e he)).1
    · exact hR_sub (Finset.mem_sdiff.mp hx2).1
  · -- Covers H D R
    intro q hq
    by_cases hqm : q ∈ M.biUnion id
    · rcases Finset.mem_biUnion.mp hqm with ⟨e, he, hqe⟩
      refine mem_closedNbhdSet.mpr ⟨pick e, Finset.mem_union_left _ (Finset.mem_image_of_mem pick he), ?_⟩
      simp only [pick, he, ↓reduceDIte]
      exact (Classical.choose_spec (hex_dom e he)).2 q hqe
    · exact mem_closedNbhdSet.mpr ⟨q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, hqm⟩),
        self_mem_closedNbhd H q⟩
  · -- |D| ≤ (|F₀|/N) * G(|R| N / |F₀|)
    have hD_card : (D.card : ℝ) ≤ (R.card : ℝ) - (M.card : ℝ) := by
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
    have hM_max : (2 / 3 : ℝ) * max 0 ((R.card : ℝ) - (F₀.card : ℝ) / (N : ℝ)) ≤ (M.card : ℝ) := by
      by_cases hneg : (R.card : ℝ) - (F₀.card : ℝ) / (N : ℝ) ≤ 0
      · rw [max_eq_left hneg, mul_zero]; exact Nat.cast_nonneg _
      · push Not at hneg
        rw [max_eq_right (le_of_lt hneg)]
        linarith
    have hG_eq : (F₀.card : ℝ) / (N : ℝ) * coveringG ((R.card : ℝ) * (N : ℝ) / (F₀.card : ℝ)) =
        (R.card : ℝ) - (2 / 3 : ℝ) * max 0 ((R.card : ℝ) - (F₀.card : ℝ) / (N : ℝ)) := by
      rw [coveringG_eq_le_two (by positivity) hc_le2]
      have hmax_mul : (F₀.card : ℝ) / (N : ℝ) * max 0 ((R.card : ℝ) * (N : ℝ) / (F₀.card : ℝ) - 1) =
          max 0 ((R.card : ℝ) - (F₀.card : ℝ) / (N : ℝ)) := by
        rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
        congr 1
        field_simp [ne_of_gt hN_pos, ne_of_gt hF_card_pos]
      have hlin : (F₀.card : ℝ) / (N : ℝ) * ((R.card : ℝ) * (N : ℝ) / (F₀.card : ℝ)) = (R.card : ℝ) := by
        field_simp [ne_of_gt hN_pos, ne_of_gt hF_card_pos]
      linarith
    linarith

/-! ### 5. Main Theorem: Concave Greedy–Fractional-Matching Cover -/

private lemma concave_greedy_aux {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {N : ℕ} (hN : 1 ≤ N)
    (F₀ : Finset W) (hF_pos : F₀.Nonempty) :
    ∀ k : ℕ, ∀ R : Finset W,
      R.card ≤ k →
      R ⊆ F₀ →
      (∀ q ∈ R, N ≤ (closedNbhd H q ∩ F₀).card) →
      ∃ D : Finset W, D ⊆ F₀ ∧ Covers H D R ∧
        (D.card : ℝ) ≤ (F₀.card : ℝ) / (N : ℝ) *
          coveringG ((R.card : ℝ) * (N : ℝ) / (F₀.card : ℝ))
  | 0, R, hk, _, _ => by
    have hR : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hR
    exact ⟨∅, Finset.empty_subset _, by simp [Covers], by simp [coveringG_zero]⟩
  | k + 1, R, hk, hR_sub, hdeg => by
    classical
    by_cases hmax2 : ∀ v ∈ F₀, (closedNbhd H v ∩ R).card ≤ 2
    · exact base_matching_cover H hN F₀ R hF_pos hR_sub hdeg hmax2
    · -- Pick v* ∈ F₀ maximizing h = |(closedNbhd H v*) ∩ R|; then h ≥ 3 and h ≥ |R| * N / |F₀|
      obtain ⟨vstar, hvstar_F, hvstar_max⟩ :=
        Finset.exists_max_image F₀ (fun v => (closedNbhd H v ∩ R).card) hF_pos
      set h : ℕ := (closedNbhd H vstar ∩ R).card
      have hh3 : 3 ≤ h := by
        push Not at hmax2
        rcases hmax2 with ⟨v, hvF, hv3⟩
        have hle := hvstar_max v hvF
        omega
      -- Double counting gives |R| * N ≤ |F₀| * h
      have hdouble : ∑ q ∈ R, (closedNbhd H q ∩ F₀).card = ∑ v ∈ F₀, (closedNbhd H v ∩ R).card := by
        simp only [Finset.card_eq_sum_ones]
        have h1 : ∀ q ∈ R, ∑ v ∈ closedNbhd H q ∩ F₀, (1 : ℕ) =
            ∑ v ∈ F₀, if q ∈ closedNbhd H v then 1 else 0 := by
          intro q _
          rw [← Finset.sum_filter]
          congr 1; ext v
          simp [Finset.mem_inter, Finset.mem_filter, mem_closedNbhd_comm, and_comm]
        have h2 : ∀ v ∈ F₀, ∑ q ∈ closedNbhd H v ∩ R, (1 : ℕ) =
            ∑ q ∈ R, if q ∈ closedNbhd H v then 1 else 0 := by
          intro v _
          rw [← Finset.sum_filter]
          congr 1; ext q
          simp [Finset.mem_inter, Finset.mem_filter, and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
      have hRN_le : R.card * N ≤ h * F₀.card := by
        calc R.card * N
            = ∑ _q ∈ R, N := by simp
          _ ≤ ∑ q ∈ R, (closedNbhd H q ∩ F₀).card := Finset.sum_le_sum hdeg
          _ = ∑ v ∈ F₀, (closedNbhd H v ∩ R).card := hdouble
          _ ≤ ∑ _v ∈ F₀, h := Finset.sum_le_sum hvstar_max
          _ = h * F₀.card := by simp [mul_comm]
      let R' : Finset W := R \ closedNbhd H vstar
      have hR'_card : R'.card + h = R.card := by
        have hsub : closedNbhd H vstar ∩ R ⊆ R := Finset.inter_subset_right
        have hsdiff : R \ (closedNbhd H vstar ∩ R) = R' := by
          ext x; simp [R', Finset.mem_sdiff]
        rw [← hsdiff, Finset.card_sdiff_add_card_eq_card hsub]
      have hR'_le_k : R'.card ≤ k := by omega
      have hR'_sub : R' ⊆ F₀ := Finset.sdiff_subset.trans hR_sub
      have hR'_deg : ∀ q ∈ R', N ≤ (closedNbhd H q ∩ F₀).card :=
        fun q hq => hdeg q (Finset.mem_sdiff.mp hq).1
      obtain ⟨D', hD'_sub, hD'_cov, hD'_card⟩ :=
        concave_greedy_aux H hN F₀ hF_pos k R' hR'_le_k hR'_sub hR'_deg
      refine ⟨insert vstar D', Finset.insert_subset hvstar_F hD'_sub, ?_, ?_⟩
      · intro q hq
        by_cases hqv : q ∈ closedNbhd H vstar
        · exact mem_closedNbhdSet.mpr ⟨vstar, Finset.mem_insert_self _ _, hqv⟩
        · have hcov' := hD'_cov (Finset.mem_sdiff.mpr ⟨hq, hqv⟩)
          rcases mem_closedNbhdSet.mp hcov' with ⟨u, huD', hqu⟩
          exact mem_closedNbhdSet.mpr ⟨u, Finset.mem_insert_of_mem huD', hqu⟩
      · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hF_card_pos : (0 : ℝ) < (F₀.card : ℝ) := by exact_mod_cast hF_pos.card_pos
        have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
        set c : ℝ := (R.card : ℝ) * (N : ℝ) / (F₀.card : ℝ)
        set a : ℝ := (R'.card : ℝ) * (N : ℝ) / (F₀.card : ℝ)
        have hch : c ≤ (h : ℝ) := by
          rw [div_le_iff₀ hF_card_pos]
          exact_mod_cast hRN_le
        have hac : a ≤ c := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hF_card_pos)
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hN_pos)
          exact_mod_cast (show R'.card ≤ R.card by omega)
        have hstep := coveringG_sub_ge_mul_inv (by positivity) hac hh3 hch
        have hca : (c - a) / (h : ℝ) = (N : ℝ) / (F₀.card : ℝ) := by
          have hR_eq : (R.card : ℝ) - (R'.card : ℝ) = (h : ℝ) := by
            have : (R'.card : ℝ) + (h : ℝ) = (R.card : ℝ) := by exact_mod_cast hR'_card
            linarith
          have h1 : c - a = (h : ℝ) * (N : ℝ) / (F₀.card : ℝ) := by
            dsimp [c, a]; rw [← sub_div, ← sub_mul, hR_eq]
          rw [h1]
          field_simp [ne_of_gt hh_pos, ne_of_gt hF_card_pos]
        have hG_inc : 1 ≤ (F₀.card : ℝ) / (N : ℝ) * (coveringG c - coveringG a) := by
          rw [hca] at hstep
          have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ (F₀.card : ℝ) / (N : ℝ) by positivity)
          have hcancel : (F₀.card : ℝ) / (N : ℝ) * ((N : ℝ) / (F₀.card : ℝ)) = 1 := by
            field_simp [ne_of_gt hN_pos, ne_of_gt hF_card_pos]
          linarith
        have hcard_ins : ((insert vstar D').card : ℝ) ≤ (D'.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le vstar D'
        linarith

/-- **Concave Greedy–Fractional-Matching Cover Lemma:**
Let $H$ be a finite simple graph, $N \ge 1$, $X \subseteq V(H)$ with $F_0 := V(H) \setminus X \neq \emptyset$,
and $R \subseteq V(H)$ such that every $q \in R$ has $|N_H[q]| \ge N$ and $N_H[q] \cap X = \emptyset$.
Then there exists $D \subseteq V(H) \setminus X$ dominating $R$ with
$$
  |D| \le \frac{|V(H) \setminus X|}{N} \, G\!\left(\frac{|R| N}{|V(H) \setminus X|}\right).
$$ -/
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
  have hR_sub : R ⊆ Finset.univ \ X := by
    intro q hq
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, ?_⟩
    exact Finset.disjoint_left.mp (hdisj q hq) (self_mem_closedNbhd H q)
  have hdeg' : ∀ q ∈ R, N ≤ (closedNbhd H q ∩ (Finset.univ \ X)).card := by
    intro q hq
    have heq : closedNbhd H q ∩ (Finset.univ \ X) = closedNbhd H q := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hv
      exact Finset.disjoint_left.mp (hdisj q hq) hv
    rw [heq]
    exact hdeg q hq
  exact concave_greedy_aux H hN (Finset.univ \ X) hF_pos R.card R le_rfl hR_sub hdeg'

/-- **Global Domination Corollary:**
Setting $X = \emptyset$ and $R = V(H)$ yields $\gamma(H) \le \frac{n}{N} G(N)$,
equivalently $P := N\gamma(H)/n \le G(N) \le 1 + \ln N$ (hence $N \ge e^{P-1}$). -/
theorem domNum_le_coveringG {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    [Nonempty W] {N : ℕ} (hN : 1 ≤ N)
    (hdeg : ∀ q : W, N ≤ (closedNbhd H q).card) :
    (domNum H : ℝ) ≤ (Fintype.card W : ℝ) / (N : ℝ) * coveringG (N : ℝ) := by
  have hF_eq : (Finset.univ \ (∅ : Finset W)) = Finset.univ := Finset.sdiff_empty
  have hF_pos : (Finset.univ \ (∅ : Finset W)).Nonempty := by
    rw [hF_eq]; exact Finset.univ_nonempty
  obtain ⟨D, _, hcov, hcard⟩ := concave_greedy_matching_cover H hN ∅ Finset.univ hF_pos
    (fun q _ => hdeg q) (fun q _ => Finset.disjoint_empty_right _)
  rw [hF_eq, Finset.card_univ] at hcard
  have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have harg : (Fintype.card W : ℝ) * (N : ℝ) / (Fintype.card W : ℝ) = (N : ℝ) := by
    field_simp [ne_of_gt hn_pos]
  rw [harg] at hcard
  have hdom : (domNum H : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast domNum_le_card hcov
  linarith

end BHK2
