module

public import DominationProducts.CoveringLemma
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# End-to-End Slope-Four Bound, Universal `11/12` Gap Bound, and Regular Pairs (`d ≥ 27`)

Self-contained Lean 4.37.0 formalizations over Mathlib's `SimpleGraph.boxProd`,
wired directly to `DominationProducts.CoveringLemma` with **zero external cover hypotheses**:
1. **`vizing_four_bound_real` / `vizing_four_bound`**:
   If $b \le 4|T| + |R_H(T)|$ for all $T \subseteq V(H)$, then
   $\gamma(G)\,b \le 4\,\gamma(G \square H)$ for every finite graph $G$.
2. **`theorem3_eleven_twelfths`**:
   For every finite graphs `G, H` and every fractional dominating function `x` of `H`,
   $\gamma(G \square H) \ge \gamma(G)(\gamma(H) - \frac{11}{12}\sum_w x_w)$.
3. **`theorem4_general`**:
   For bounded-ratio pairs ($\Delta + 1 \le \kappa(\delta + 1)$), proves both
   $\gamma(G \square H) \ge (1 - \frac{11}{6}\frac{\kappa G(\kappa a)}{a})\gamma(G)\gamma(H)$
   and exact Vizing whenever $G(\kappa a)G(\kappa b) \le \frac{ab}{\kappa(a+b)-1}$.
4. **`harmonic_sq_le_regular_ge_27` and `theorem4_regular_ge_27`**:
   Exact Vizing inequality $\gamma(G)\gamma(H) \le \gamma(G \square H)$ for every pair
   of $d$-regular finite graphs with $d \ge 27$.
-/

@[expose] public section

namespace DominationProducts

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### Part 1: Elementary Exponential Bounds & Bernstein Polynomial Identity -/

/-- Fourth-order Taylor lower bound $1 + x + \frac{x^2}{2} + \frac{x^3}{6} + \frac{x^4}{24} \le e^x$ for $x \ge 0$. -/
private lemma poly4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- Alternating cubic Taylor lower bound $1 - x + \frac{x^2}{2} - \frac{x^3}{6} \le e^{-x}$ for $x \ge 0$. -/
private lemma poly3_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  -- f(x) = exp(-x) - (1 - x + x^2/2 - x^3/6) has f(0)=0, f'(0)=0, f''(x) = exp(-x) - (1 - x) ≥ 0
  let f : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  let df : ℝ → ℝ := fun u => -Real.exp (-u) + (1 - u + u ^ 2 / 2)
  have hdf : ∀ u : ℝ, HasDerivAt f (df u) u := by
    intro u
    have h1 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_neg u).exp
    have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
        (0 - 1 + 2 * u ^ 1 / 2 - 3 * u ^ 2 / 6) u := by
      have ha := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      have hb := ((hasDerivAt_pow 2 u).div_const (2 : ℝ))
      have hc := ((hasDerivAt_pow 3 u).div_const (6 : ℝ))
      exact (ha.add hb).sub hc
    convert h1.sub h2 using 1
    dsimp only [df]; ring
  have hddf : ∀ u : ℝ, HasDerivAt df (Real.exp (-u) - 1 + u) u := by
    intro u
    have h1 : HasDerivAt (fun t => -Real.exp (-t)) (-(Real.exp (-u) * (-1))) u :=
      ((hasDerivAt_neg u).exp).neg
    have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2)
        (0 - 1 + 2 * u ^ 1 / 2) u := by
      exact ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
        ((hasDerivAt_pow 2 u).div_const (2 : ℝ))
    convert h1.add h2 using 1
    ring
  have hdf_mono : MonotoneOn df (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => (hddf u).continuousAt.continuousWithinAt
    · exact fun u _ => (hddf u).differentiableAt.differentiableWithinAt
    · intro u _
      rw [(hddf u).deriv]
      linarith [Real.add_one_le_exp (-u)]
  have hdf_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ df u := by
    intro u hu
    have h0 : df 0 = 0 := by simp [df]
    rw [← h0]
    exact hdf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => (hdf u).continuousAt.continuousWithinAt
    · exact fun u _ => (hdf u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hdf u).deriv]
      exact hdf_nn u (interior_subset hu)
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 ≤ f x := hf0 ▸ hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  dsimp only [f] at hfx
  linarith

/-- Pointwise slope-4 price inequality . -/
private lemma slope4_pointwise {t y : ℝ} (ht : 0 ≤ t) (hy1 : t ≤ y) (hy2 : 4 - 3 * t ≤ y) :
    let d : ℝ := if t < 1 then t / (4 - 3 * t) else 1
    4 + (t - 4) * Real.exp (-(2 / 3) * t) + t * (4 - d) * Real.exp (-(2 / 3) * y) ≤ 4 * t := by
  intro d
  by_cases ht1 : 1 ≤ t
  · have hd : d = 1 := by simp [d, not_lt.mpr ht1]
    rw [hd]
    have hey : Real.exp (-(2 / 3) * y) ≤ Real.exp (-(2 / 3) * t) :=
      Real.exp_le_exp.mpr (by linarith)
    have het : Real.exp (-(2 / 3) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-(2 / 3) * t)]
  · have htlt : t < 1 := not_le.mp ht1
    have hd : d = t / (4 - 3 * t) := by simp [d, htlt]
    rw [hd]
    set u : ℝ := 4 - 3 * t
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    set x : ℝ := (8 / 3 : ℝ) * (1 - t)
    have hx_nn : 0 ≤ x := by dsimp only [x]; linarith
    set p : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
    have hp_ge1 : 1 ≤ p := by
      dsimp only [p]
      have : 0 ≤ x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
      linarith
    have hp_pos : 0 < p := by linarith
    have hp_le : p ≤ Real.exp x := poly4_le_exp hx_nn
    have hey_le : Real.exp (-(2 / 3) * y) ≤ Real.exp (-(2 / 3) * t) / p := by
      rw [le_div_iff₀ hp_pos]
      have hsub : -(2 / 3) * y + x ≤ -(2 / 3) * t := by dsimp only [x]; linarith
      calc Real.exp (-(2 / 3) * y) * p
          ≤ Real.exp (-(2 / 3) * y) * Real.exp x :=
            mul_le_mul_of_nonneg_left hp_le (Real.exp_pos _).le
        _ = Real.exp (-(2 / 3) * y + x) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(2 / 3) * t) := Real.exp_le_exp.mpr hsub
    set q : ℝ := 1 - (2 / 3) * t + ((2 / 3) * t) ^ 2 / 2 - ((2 / 3) * t) ^ 3 / 6
    have hq_le : q ≤ Real.exp (-(2 / 3) * t) := by
      have := poly3_le_exp_neg (x := (2 / 3) * t) (by linarith)
      simpa [q, neg_mul] using this
    have hcoeff_nn : 0 ≤ (4 - t) * u * p - t * (4 * u - t) := by
      have h1 : (4 - t) * u ≤ (4 - t) * u * p := by
        nlinarith [mul_pos (show 0 < 4 - t by linarith) hu_pos]
      have h2 : (4 - t) * u - t * (4 * u - t) = 16 * (1 - t) ^ 2 := by
        dsimp only [u]; ring
      nlinarith [sq_nonneg (1 - t)]
    -- Exact 8-term Bernstein polynomial identity on [0, 1]
    have hbern : ((4 - t) * u * p - t * (4 * u - t)) * q - 4 * u * p * (1 - t) =
        t * (1 - t) * (
          (476 / 729 : ℝ) * (1 - t) ^ 7 +
          (125092 / 2187 : ℝ) * t * (1 - t) ^ 6 +
          (3548356 / 19683 : ℝ) * t ^ 2 * (1 - t) ^ 5 +
          (4591588 / 19683 : ℝ) * t ^ 3 * (1 - t) ^ 4 +
          (338972 / 2187 : ℝ) * t ^ 4 * (1 - t) ^ 3 +
          (116780 / 2187 : ℝ) * t ^ 5 * (1 - t) ^ 2 +
          (1868 / 243 : ℝ) * t ^ 6 * (1 - t) +
          (4 / 81 : ℝ) * t ^ 7) := by
      dsimp only [p, q, x, u]; ring
    have hbern_nn : 0 ≤ ((4 - t) * u * p - t * (4 * u - t)) * q - 4 * u * p * (1 - t) := by
      rw [hbern]
      have h1mt : 0 ≤ 1 - t := by linarith
      positivity
    have hmul_exp : 4 * u * p * (1 - t) ≤
        ((4 - t) * u * p - t * (4 * u - t)) * Real.exp (-(2 / 3) * t) := by
      have := mul_le_mul_of_nonneg_left hq_le hcoeff_nn
      linarith
    have h4md : 4 - t / u = (4 * u - t) / u := by field_simp
    have h4md_nn : 0 ≤ t * (4 - t / u) := by
      rw [h4md]
      have : 0 ≤ 4 * u - t := by dsimp only [u]; linarith
      positivity
    have hstep1 : t * (4 - t / u) * Real.exp (-(2 / 3) * y) ≤
        t * (4 - t / u) * (Real.exp (-(2 / 3) * t) / p) :=
      mul_le_mul_of_nonneg_left hey_le h4md_nn
    have hcomb : (4 - 4 * t) + (t - 4) * Real.exp (-(2 / 3) * t) +
        t * (4 - t / u) * (Real.exp (-(2 / 3) * t) / p) ≤ 0 := by
      have hup_pos : 0 < u * p := mul_pos hu_pos hp_pos
      have hrewrite : u * p * ((4 - 4 * t) + (t - 4) * Real.exp (-(2 / 3) * t) +
          t * (4 - t / u) * (Real.exp (-(2 / 3) * t) / p)) =
          4 * u * p * (1 - t) - ((4 - t) * u * p - t * (4 * u - t)) * Real.exp (-(2 / 3) * t) := by
        field_simp; ring
      nlinarith
    linarith

/-! ### Part 2: Finite Product Distribution on `Finset V` -/

/-- Product weight on subsets of `U ⊆ V`: $\prod_{i \in R} p_i \prod_{i \in U \setminus R} (1 - p_i)$. -/
private def prodProbSub (p : V → ℝ) (U R : Finset V) : ℝ :=
  (∏ i ∈ R, p i) * (∏ i ∈ U \ R, (1 - p i))

omit [Fintype V] in
private lemma prodProbSub_nonneg {p : V → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (U R : Finset V) : 0 ≤ prodProbSub p U R := by
  unfold prodProbSub
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i _ => hp0 i
  · exact Finset.prod_nonneg fun i _ => by linarith [hp1 i]

omit [Fintype V] in
/-- Key disjoint-event identity for product measure over `U.powerset`. -/
private lemma sum_prodProbSub_disjoint (p : V → ℝ) (U S : Finset V) :
    ∑ R ∈ U.powerset, (if Disjoint R S then prodProbSub p U R else 0) =
      ∏ i ∈ U ∩ S, (1 - p i) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [prodProbSub]
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ R ∈ U.powerset, (if Disjoint R S then prodProbSub p (insert a U) R else 0) =
          (1 - p a) * ∑ R ∈ U.powerset, (if Disjoint R S then prodProbSub p U R else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro R hR
        have haR : a ∉ R := fun h => ha (mem_powerset.mp hR h)
        have hsdiff : insert a U \ R = insert a (U \ R) := Finset.insert_sdiff_of_notMem U haR
        have haUR : a ∉ U \ R := fun h => ha (mem_sdiff.mp h).1
        split_ifs
        · unfold prodProbSub
          rw [hsdiff, Finset.prod_insert haUR]; ring
        · ring
      have h2 : ∑ R ∈ U.powerset.image (insert a),
            (if Disjoint R S then prodProbSub p (insert a U) R else 0) =
          (if a ∈ S then 0 else p a * ∑ R ∈ U.powerset, (if Disjoint R S then prodProbSub p U R else 0)) := by
        rw [Finset.sum_image]
        · by_cases haS : a ∈ S
          · simp only [haS, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro R _
            have hnd : ¬ Disjoint (insert a R) S := fun h =>
              Finset.disjoint_left.mp h (mem_insert_self a R) haS
            simp [hnd]
          · simp only [haS, ↓reduceIte, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro R hR
            have haR : a ∉ R := fun h => ha (mem_powerset.mp hR h)
            have hdisj_iff : Disjoint (insert a R) S ↔ Disjoint R S := by
              rw [Finset.disjoint_insert_left]; simp [haS]
            have hsdiff : insert a U \ insert a R = U \ R := by
              ext x; simp only [mem_sdiff, mem_insert]
              by_cases hxa : x = a
              · subst hxa; simp [ha]
              · simp [hxa]
            simp only [hdisj_iff]
            split_ifs
            · unfold prodProbSub
              rw [Finset.prod_insert haR, hsdiff]; ring
            · ring
        · intro R1 hR1 R2 hR2 heq
          have ha1 : a ∉ R1 := fun h => ha (mem_powerset.mp hR1 h)
          have ha2 : a ∉ R2 := fun h => ha (mem_powerset.mp hR2 h)
          have := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      by_cases haS : a ∈ S
      · have hint : insert a U ∩ S = insert a (U ∩ S) := Finset.insert_inter_of_mem haS
        have haUS : a ∉ U ∩ S := fun h => ha (mem_inter.mp h).1
        simp only [haS, ↓reduceIte, add_zero, hint, Finset.prod_insert haUS]
      · have hint : insert a U ∩ S = U ∩ S := Finset.insert_inter_of_notMem haS
        simp only [haS, ↓reduceIte, hint]
        ring
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      rcases mem_image.mp hR2 with ⟨R', _, rfl⟩
      exact ha (mem_powerset.mp hR1 (mem_insert_self a R'))

private lemma sum_prodProb_eq_one (p : V → ℝ) :
    ∑ R : Finset V, prodProbSub p Finset.univ R = 1 := by
  have h := sum_prodProbSub_disjoint p Finset.univ ∅
  simpa [Finset.powerset_univ] using h

private lemma sum_prodProb_disjoint_univ (p : V → ℝ) (S : Finset V) :
    ∑ R : Finset V, (if Disjoint R S then prodProbSub p Finset.univ R else 0) =
      ∏ i ∈ S, (1 - p i) := by
  have h := sum_prodProbSub_disjoint p Finset.univ S
  simpa [Finset.powerset_univ, Finset.univ_inter] using h

private lemma sum_prodProb_card (p : V → ℝ) :
    ∑ R : Finset V, prodProbSub p Finset.univ R * (R.card : ℝ) = ∑ g : V, p g := by
  have h1 : ∀ R : Finset V,
      prodProbSub p Finset.univ R * (R.card : ℝ) =
      ∑ g : V, (prodProbSub p Finset.univ R - if Disjoint R {g} then prodProbSub p Finset.univ R else 0) := by
    intro R
    have hcard : (R.card : ℝ) = ∑ g : V, (1 - if Disjoint R {g} then (1 : ℝ) else 0) := by
      simp only [Finset.disjoint_singleton_right]
      have : (R.card : ℝ) = ∑ g : V, if g ∈ R then (1 : ℝ) else 0 := by simp
      rw [this]
      apply Finset.sum_congr rfl
      intro g _; by_cases hg : g ∈ R <;> simp [hg]
    rw [hcard, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _; split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_sub_distrib, sum_prodProb_eq_one, sum_prodProb_disjoint_univ, Finset.prod_singleton]
  ring

/-! ### Part 3: Self-Contained Slope-4 Bound (`vizing_four_bound_real` & `vizing_four_bound`) -/

/-- **Slope-4 Bound (real form):**
If `b ≤ 4|T| + |R_H(T)|` for every `T ⊆ V(H)`, then `γ(G) * b ≤ 4 * γ(G □ H)` for every `G`. -/
theorem vizing_four_bound_real (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (b : ℝ) (hb : ∀ T : Finset W, b ≤ 4 * (T.card : ℝ) + ((missedSet H T).card : ℝ)) :
    (domNum G : ℝ) * b ≤ 4 * (domNum (G □ H) : ℝ) := by
  classical
  by_cases hb0 : b ≤ 0
  · have h1 : (domNum G : ℝ) * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hb0
    have h2 : (0 : ℝ) ≤ 4 * (domNum (G □ H) : ℝ) := by positivity
    linarith
  have hb_pos : 0 < b := not_le.mp hb0
  set r : ℝ := b / 4
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  obtain ⟨D, hD, hDcard⟩ := exists_min_domSet (G □ H)
  rw [← hDcard]
  let a : V → ℕ := fun g => (rowSlice D g).card
  let z : V → ℝ := fun g => (a g : ℝ) / r
  let d : V → ℝ := fun g => if z g < 1 then z g / (4 - 3 * z g) else 1
  have hz_nn : ∀ g, 0 ≤ z g := fun g => div_nonneg (Nat.cast_nonneg _) hr_pos.le
  have hd_bounds : ∀ g, 0 ≤ d g ∧ d g ≤ 1 := by
    intro g
    dsimp only [d]
    split_ifs with hlt
    · have hden : 0 < 4 - 3 * z g := by linarith
      constructor
      · exact div_nonneg (hz_nn g) hden.le
      · rw [div_le_one hden]; linarith
    · exact ⟨by norm_num, le_rfl⟩
  have hnbhd_sum : ∀ g : V,
      max (z g) (4 - 3 * z g) ≤ ∑ i ∈ closedNbhd G g, z i := by
    intro g
    rw [max_le_iff]
    constructor
    · exact Finset.single_le_sum (fun i _ => hz_nn i) (self_mem_closedNbhd G g)
    · -- Every h ∈ missedSet H (rowSlice D g) appears in rowSlice D i for some i ∈ openNbhd G g
      have hmiss_le : (missedSet H (rowSlice D g)).card ≤ ∑ i ∈ openNbhd G g, a i := by
        have hsub : missedSet H (rowSlice D g) ⊆ (openNbhd G g).biUnion (rowSlice D) := by
          intro h hh
          obtain ⟨g', hgg', hhg'⟩ := vertical_dom_of_not_mem_closedNbhdSet hD (mem_missedSet.mp hh)
          exact mem_biUnion.mpr ⟨g', mem_openNbhd.mpr hgg', hhg'⟩
        exact (card_le_card hsub).trans Finset.card_biUnion_le
      have hb_g := hb (rowSlice D g)
      have hmiss_q : ((missedSet H (rowSlice D g)).card : ℝ) ≤ ∑ i ∈ openNbhd G g, (a i : ℝ) := by
        exact_mod_cast hmiss_le
      have hsum_nbhd : ∑ i ∈ closedNbhd G g, z i = z g + ∑ i ∈ openNbhd G g, z i := by
        rw [closedNbhd_eq_insert_openNbhd, Finset.sum_insert (not_mem_openNbhd_self G g)]
      rw [hsum_nbhd]
      have hopen_eq : ∑ i ∈ openNbhd G g, z i = (∑ i ∈ openNbhd G g, (a i : ℝ)) / r := by
        dsimp only [z]; rw [Finset.sum_div]
      rw [hopen_eq, show 4 - 3 * z g = (b - 3 * (a g : ℝ)) / r by dsimp only [z, r]; field_simp]
      have hadd : z g + (∑ i ∈ openNbhd G g, (a i : ℝ)) / r =
          ((a g : ℝ) + ∑ i ∈ openNbhd G g, (a i : ℝ)) / r := by
        dsimp only [z]; ring
      rw [hadd, div_le_div_iff_of_pos_right hr_pos]
      dsimp only [a] at *
      linarith

  -- Step 1: Discounted-cover exchange inequality for EVERY R : Finset V
  have hdet : ∀ R : Finset V,
      b * ((domNum G : ℝ) - (R.card : ℝ)) ≤
        (∑ g ∈ Finset.univ \ R, (a g : ℝ)) +
        (∑ g ∈ Finset.univ \ closedNbhdSet G R, (a g : ℝ) * (4 - d g)) := by
    intro R
    set U : Finset V := Finset.univ \ closedNbhdSet G R
    let w : V → ℝ := fun g => if g ∈ U then d g else 0
    have hw_bounds : ∀ g, 0 ≤ w g ∧ w g ≤ 1 := by
      intro g; dsimp only [w]; split_ifs
      · exact hd_bounds g
      · exact ⟨le_rfl, by norm_num⟩
    -- Choose M covering U minimizing ∑_{i ∈ M} (1 - w i)
    let 𝒞 : Finset (Finset V) := Finset.univ.powerset.filter (fun X => Covers G X U)
    have h𝒞_ne : 𝒞.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ U), covers_self G U⟩⟩
    obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image 𝒞 (fun X => ∑ i ∈ X, (1 - w i)) h𝒞_ne
    have hM_cov : Covers G M U := (mem_filter.mp hM_mem).2
    have hRM_dom : IsDomSet G (R ∪ M) := by
      intro g _
      by_cases hgR : g ∈ closedNbhdSet G R
      · exact closedNbhdSet_mono Finset.subset_union_left hgR
      · exact closedNbhdSet_mono Finset.subset_union_right (hM_cov (mem_sdiff.mpr ⟨mem_univ g, hgR⟩))
    have hγ_le : (domNum G : ℝ) ≤ (R.card : ℝ) + (M.card : ℝ) := by
      have := (domNum_le_card hRM_dom).trans (card_union_le R M)
      exact_mod_cast this
    -- Assign each u ∈ U to a center assign u ∈ M (with assign u = u if u ∈ M ∩ U)
    have hassign_ex : ∀ u ∈ U, ∃ i ∈ M, u ∈ closedNbhd G i ∧ (u ∈ M → i = u) := by
      intro u hu
      by_cases huM : u ∈ M
      · exact ⟨u, huM, self_mem_closedNbhd G u, fun _ => rfl⟩
      · rcases mem_closedNbhdSet.mp (hM_cov hu) with ⟨i, hiM, hui⟩
        exact ⟨i, hiM, hui, fun h => absurd h huM⟩
    let assign : V → V := fun u =>
      if hu : u ∈ U then Classical.choose (hassign_ex u hu) else u
    have hassign_spec : ∀ u ∈ U, assign u ∈ M ∧ u ∈ closedNbhd G (assign u) ∧ (u ∈ M → assign u = u) := by
      intro u hu
      have := Classical.choose_spec (hassign_ex u hu)
      simpa [assign, hu] using this
    let Upart : V → Finset V := fun i => U.filter (fun u => assign u = i)
    let C : V → Finset W := fun i => (Upart i).biUnion (rowSlice D)
    let F : V → Finset W := fun i => missedSet H (C i)
    have hUpart_sum : ∑ i ∈ M, (C i).card ≤ ∑ g ∈ U, a g := by
      calc ∑ i ∈ M, (C i).card
          ≤ ∑ i ∈ M, ∑ g ∈ Upart i, a g := Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
        _ = ∑ g ∈ M.biUnion Upart, a g := by
            symm
            apply Finset.sum_biUnion
            intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro u hui huj
            exact hij ((mem_filter.mp hui).2.symm.trans (mem_filter.mp huj).2)
        _ = ∑ g ∈ U, a g := by
            congr 1; ext g
            simp only [mem_biUnion, Upart, mem_filter]
            constructor
            · rintro ⟨_, _, hgU, _⟩; exact hgU
            · intro hgU; exact ⟨assign g, (hassign_spec g hgU).1, hgU, rfl⟩
    have hC_ge_a : ∀ i ∈ M ∩ U, a i ≤ (C i).card := by
      intro i hi
      rcases mem_inter.mp hi with ⟨hiM, hiU⟩
      have hiUi : i ∈ Upart i := mem_filter.mpr ⟨hiU, (hassign_spec i hiU).2.2 hiM⟩
      exact card_le_card (Finset.subset_biUnion_of_mem (rowSlice D) hiUi)
    -- Lower bound on ∑_{i ∈ M} (1 - w i) * |F i|
    have hLHS : b * (M.card : ℝ) - 4 * (∑ g ∈ U, (a g : ℝ)) -
        (∑ g ∈ M ∩ U, w g * (b - 4 * (a g : ℝ))) ≤
        ∑ i ∈ M, (1 - w i) * ((F i).card : ℝ) := by
      have h1 : ∑ i ∈ M, (1 - w i) * (b - 4 * ((C i).card : ℝ)) ≤
          ∑ i ∈ M, (1 - w i) * ((F i).card : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        apply mul_le_mul_of_nonneg_left _ (by linarith [(hw_bounds i).2])
        linarith [hb (C i)]
      have h2 : ∑ i ∈ M, (1 - w i) * (b - 4 * ((C i).card : ℝ)) =
          b * (M.card : ℝ) - 4 * (∑ i ∈ M, ((C i).card : ℝ)) -
          ∑ i ∈ M ∩ U, w i * (b - 4 * ((C i).card : ℝ)) := by
        have hsplit : ∀ i ∈ M, (1 - w i) * (b - 4 * ((C i).card : ℝ)) =
            b - 4 * ((C i).card : ℝ) - w i * (b - 4 * ((C i).card : ℝ)) := fun i _ => by ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_comm (M.card : ℝ) b, ← Finset.mul_sum]
        congr 1
        have hMU : ∑ i ∈ M, w i * (b - 4 * ((C i).card : ℝ)) =
            ∑ i ∈ M ∩ U, w i * (b - 4 * ((C i).card : ℝ)) := by
          have : ∑ i ∈ M, w i * (b - 4 * ((C i).card : ℝ)) =
              ∑ i ∈ M, if i ∈ U then w i * (b - 4 * ((C i).card : ℝ)) else 0 := by
            apply Finset.sum_congr rfl; intro i _; dsimp only [w]; split_ifs <;> ring
          rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
        exact hMU
      have h3 : ∑ i ∈ M ∩ U, w i * (b - 4 * ((C i).card : ℝ)) ≤
          ∑ g ∈ M ∩ U, w g * (b - 4 * (a g : ℝ)) := by
        apply Finset.sum_le_sum; intro i hi
        have hle : (a i : ℝ) ≤ ((C i).card : ℝ) := by exact_mod_cast hC_ge_a i hi
        nlinarith [(hw_bounds i).1]
      have h4 : ∑ i ∈ M, ((C i).card : ℝ) ≤ ∑ g ∈ U, (a g : ℝ) := by exact_mod_cast hUpart_sum
      linarith
    -- Upper bound on ∑_{i ∈ M} (1 - w i) * |F i| by swapping (M \ M_h) ∪ Q_h
    have hRHS : ∑ i ∈ M, (1 - w i) * ((F i).card : ℝ) ≤
        (∑ g ∈ Finset.univ \ R, (a g : ℝ)) - (∑ g ∈ M ∩ U, (a g : ℝ)) -
        (∑ g ∈ U \ M, w g * (a g : ℝ)) := by
      have hswap_F : ∑ i ∈ M, (1 - w i) * ((F i).card : ℝ) =
          ∑ h : W, ∑ i ∈ M.filter (fun i => h ∈ F i), (1 - w i) := by
        have hstep : ∀ i ∈ M, (1 - w i) * ((F i).card : ℝ) =
            ∑ h : W, if h ∈ F i then (1 - w i) else 0 := by
          intro i _
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _
        rw [← Finset.sum_filter]
      rw [hswap_F]
      have hper_h : ∀ h : W,
          ∑ i ∈ M.filter (fun i => h ∈ F i), (1 - w i) ≤
          ∑ g' ∈ ((Finset.univ \ R).filter (fun g' => h ∈ rowSlice D g')) \ (M ∩ U), (1 - w g') := by
        intro h
        set Mh := M.filter (fun i => h ∈ F i)
        set Qh := (Finset.univ \ R).filter (fun g' => h ∈ rowSlice D g')
        have hcov' : Covers G ((M \ Mh) ∪ Qh) U := by
          intro u hu
          let i := assign u
          have hiM : i ∈ M := (hassign_spec u hu).1
          have hui : u ∈ closedNbhd G i := (hassign_spec u hu).2.1
          by_cases hiMh : i ∈ Mh
          · have hhFi : h ∈ F i := (mem_filter.mp hiMh).2
            have hh_not : h ∉ closedNbhdSet H (rowSlice D u) := by
              intro hmem
              have hsub : rowSlice D u ⊆ C i :=
                Finset.subset_biUnion_of_mem (rowSlice D) (mem_filter.mpr ⟨hu, rfl⟩)
              exact mem_missedSet.mp hhFi (closedNbhdSet_mono hsub hmem)
            obtain ⟨g', hug', hhg'⟩ := vertical_dom_of_not_mem_closedNbhdSet hD hh_not
            have hg'R : g' ∉ R := by
              intro hg'R
              have : u ∈ closedNbhdSet G R :=
                mem_closedNbhdSet.mpr ⟨g', hg'R, mem_closedNbhd.mpr (Or.inr (G.adj_symm hug'))⟩
              exact (mem_sdiff.mp hu).2 this
            have hg'Qh : g' ∈ Qh := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ g', hg'R⟩, hhg'⟩
            exact mem_closedNbhdSet.mpr ⟨g', mem_union_right _ hg'Qh,
              mem_closedNbhd.mpr (Or.inr (G.adj_symm hug'))⟩
          · exact mem_closedNbhdSet.mpr ⟨i, mem_union_left _ (mem_sdiff.mpr ⟨hiM, hiMh⟩), hui⟩
        have hmin' := hM_min ((M \ Mh) ∪ Qh)
          (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hcov'⟩)
        have hMh_sub : Mh ⊆ M := Finset.filter_subset _ M
        have hM_split : ∑ i ∈ M, (1 - w i) =
            (∑ i ∈ M \ Mh, (1 - w i)) + (∑ i ∈ Mh, (1 - w i)) := by
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hMh_sub]
        have hunion_le : ∑ i ∈ (M \ Mh) ∪ Qh, (1 - w i) ≤
            (∑ i ∈ M \ Mh, (1 - w i)) + (∑ g' ∈ Qh \ (M ∩ U), (1 - w g')) := by
          have hsub_u : (M \ Mh) ∪ Qh = (M \ Mh) ∪ (Qh \ (M \ Mh)) := by
            ext x; by_cases hx : x ∈ M \ Mh <;> simp [hx]
          rw [hsub_u, Finset.sum_union Finset.disjoint_sdiff]
          apply add_le_add le_rfl
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun g' _ _ => by linarith [(hw_bounds g').2])
          intro g' hg'
          rcases mem_sdiff.mp hg' with ⟨hg'Qh, hg'not⟩
          refine mem_sdiff.mpr ⟨hg'Qh, fun hg'MU => hg'not ?_⟩
          rcases mem_inter.mp hg'MU with ⟨hg'M, hg'U⟩
          refine mem_sdiff.mpr ⟨hg'M, fun hg'Mh => ?_⟩
          have hhFg' : h ∈ F g' := (mem_filter.mp hg'Mh).2
          have hg'Ug' : g' ∈ Upart g' := mem_filter.mpr ⟨hg'U, (hassign_spec g' hg'U).2.2 hg'M⟩
          have hhCg' : h ∈ C g' := mem_biUnion.mpr ⟨g', hg'Ug', (mem_filter.mp hg'Qh).2⟩
          exact mem_missedSet.mp hhFg' (subset_closedNbhdSet H (C g') hhCg')
        linarith
      calc ∑ h : W, ∑ i ∈ M.filter (fun i => h ∈ F i), (1 - w i)
          ≤ ∑ h : W, ∑ g' ∈ ((Finset.univ \ R).filter (fun g' => h ∈ rowSlice D g')) \ (M ∩ U), (1 - w g') :=
            Finset.sum_le_sum fun h _ => hper_h h
        _ = ∑ g' ∈ (Finset.univ \ R) \ (M ∩ U), (1 - w g') * (a g' : ℝ) := by
            have h1 : ∀ h : W,
                (∑ g' ∈ ((Finset.univ \ R).filter (fun g' => h ∈ rowSlice D g')) \ (M ∩ U), (1 - w g')) =
                ∑ g' ∈ (Finset.univ \ R) \ (M ∩ U), if h ∈ rowSlice D g' then (1 - w g') else 0 := by
              intro h
              rw [← Finset.sum_filter]
              congr 1; ext g'; simp [mem_sdiff, mem_filter]; tauto
            simp_rw [h1]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro g' _
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = (∑ g ∈ Finset.univ \ R, (a g : ℝ)) - (∑ g ∈ M ∩ U, (a g : ℝ)) -
            (∑ g ∈ U \ M, w g * (a g : ℝ)) := by
            have hMU_sub : M ∩ U ⊆ Finset.univ \ R := by
              intro g hg
              have hgU : g ∈ U := (mem_inter.mp hg).2
              exact mem_sdiff.mpr ⟨mem_univ g, fun hgR => (mem_sdiff.mp hgU).2 (subset_closedNbhdSet G R hgR)⟩
            have hsum_sub : ∑ g ∈ (Finset.univ \ R) \ (M ∩ U), (1 - w g) * (a g : ℝ) =
                (∑ g ∈ (Finset.univ \ R) \ (M ∩ U), (a g : ℝ)) -
                (∑ g ∈ (Finset.univ \ R) \ (M ∩ U), w g * (a g : ℝ)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro g _; ring
            rw [hsum_sub]
            have hA : ∑ g ∈ (Finset.univ \ R) \ (M ∩ U), (a g : ℝ) =
                (∑ g ∈ Finset.univ \ R, (a g : ℝ)) - (∑ g ∈ M ∩ U, (a g : ℝ)) := by
              have := Finset.sum_sdiff hMU_sub (f := fun g => (a g : ℝ))
              linarith
            have hB : ∑ g ∈ (Finset.univ \ R) \ (M ∩ U), w g * (a g : ℝ) =
                ∑ g ∈ U \ M, w g * (a g : ℝ) := by
              have hstep : ∑ g ∈ (Finset.univ \ R) \ (M ∩ U), w g * (a g : ℝ) =
                  ∑ g ∈ (Finset.univ \ R) \ (M ∩ U), if g ∈ U then w g * (a g : ℝ) else 0 := by
                apply Finset.sum_congr rfl; intro g _; dsimp only [w]; split_ifs <;> ring
              rw [hstep, ← Finset.sum_filter]
              congr 1; ext g
              simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_inter]
              constructor
              · rintro ⟨⟨_, hnotMU⟩, hgU⟩
                exact ⟨hgU, fun hgM => hnotMU ⟨hgM, hgU⟩⟩
              · rintro ⟨hgU, hgM⟩
                exact ⟨⟨fun hgR => (mem_sdiff.mp hgU).2 (subset_closedNbhdSet G R hgR),
                  fun h => hgM h.1⟩, hgU⟩
            rw [hA, hB]
    -- Combine hLHS and hRHS using a_g - w_g (b - 4 a_g) ≥ a_g * d_g for g ∈ M ∩ U
    have hMU_key : ∑ g ∈ M ∩ U, (a g : ℝ) * d g ≤
        ∑ g ∈ M ∩ U, ((a g : ℝ) - w g * (b - 4 * (a g : ℝ))) := by
      apply Finset.sum_le_sum; intro g hg
      have hgU : g ∈ U := (mem_inter.mp hg).2
      have hwg : w g = d g := by simp [w, hgU]
      rw [hwg]
      have ha_eq : (a g : ℝ) = r * z g := by dsimp only [z]; field_simp
      have hb_eq : b = 4 * r := by dsimp only [r]; ring
      rw [ha_eq, hb_eq]
      dsimp only [d]
      split_ifs with hlt
      · have hden : 0 < 4 - 3 * z g := by linarith
        have hne : 4 - 3 * z g ≠ 0 := hden.ne'
        have hcancel : (4 - 3 * z g) * (z g / (4 - 3 * z g)) = z g := mul_div_cancel₀ _ hne
        have hmul : (4 - 3 * z g) * (r * z g * (z g / (4 - 3 * z g))) ≤
            (4 - 3 * z g) * (r * z g - z g / (4 - 3 * z g) * (4 * r - 4 * (r * z g))) := by
          have hL : (4 - 3 * z g) * (r * z g * (z g / (4 - 3 * z g))) = r * z g * ((4 - 3 * z g) * (z g / (4 - 3 * z g))) := by ring
          have hR : (4 - 3 * z g) * (r * z g - z g / (4 - 3 * z g) * (4 * r - 4 * (r * z g))) =
              (4 - 3 * z g) * (r * z g) - ((4 - 3 * z g) * (z g / (4 - 3 * z g))) * (4 * r - 4 * (r * z g)) := by ring
          rw [hL, hR, hcancel]
          linarith
        exact le_of_mul_le_mul_left hmul hden
      · push Not at hlt
        nlinarith [hr_pos]
    have hU_split : ∑ g ∈ U, (a g : ℝ) * (4 - d g) =
        4 * (∑ g ∈ U, (a g : ℝ)) - (∑ g ∈ M ∩ U, (a g : ℝ) * d g) -
        (∑ g ∈ U \ M, w g * (a g : ℝ)) := by
      have h1 : ∑ g ∈ U, (a g : ℝ) * (4 - d g) =
          4 * (∑ g ∈ U, (a g : ℝ)) - ∑ g ∈ U, (a g : ℝ) * d g := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro g _; ring
      have h2 : ∑ g ∈ U, (a g : ℝ) * d g =
          (∑ g ∈ M ∩ U, (a g : ℝ) * d g) + (∑ g ∈ U \ M, w g * (a g : ℝ)) := by
        have hUM : U = (M ∩ U) ∪ (U \ M) := by
          ext g; by_cases hgM : g ∈ M <;> simp [hgM]
        have hdisj : Disjoint (M ∩ U) (U \ M) := Finset.disjoint_left.mpr fun g h1 h2 =>
          (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
        calc ∑ g ∈ U, (a g : ℝ) * d g
            = ∑ g ∈ (M ∩ U) ∪ (U \ M), (a g : ℝ) * d g :=
              congrArg (fun X => ∑ g ∈ X, (a g : ℝ) * d g) hUM
          _ = (∑ g ∈ M ∩ U, (a g : ℝ) * d g) + (∑ g ∈ U \ M, (a g : ℝ) * d g) :=
              Finset.sum_union hdisj
          _ = (∑ g ∈ M ∩ U, (a g : ℝ) * d g) + (∑ g ∈ U \ M, w g * (a g : ℝ)) := by
              congr 1
              apply Finset.sum_congr rfl; intro g hg
              have hgU : g ∈ U := (mem_sdiff.mp hg).1
              simp [w, hgU, mul_comm]
      linarith
    have hMU_sub : ∑ g ∈ M ∩ U, ((a g : ℝ) - w g * (b - 4 * (a g : ℝ))) =
        (∑ g ∈ M ∩ U, (a g : ℝ)) - (∑ g ∈ M ∩ U, w g * (b - 4 * (a g : ℝ))) :=
      Finset.sum_sub_distrib _ _
    have hstep_M : b * (M.card : ℝ) ≤
        (∑ g ∈ Finset.univ \ R, (a g : ℝ)) + (∑ g ∈ U, (a g : ℝ) * (4 - d g)) := by
      linarith
    nlinarith [hb_pos]

  -- Step 2: Average hdet over product distribution p_i = 1 - exp(-(2/3) * z_i)
  let p : V → ℝ := fun i => 1 - Real.exp (-(2 / 3) * z i)
  have hp0 : ∀ i, 0 ≤ p i := fun i => by
    dsimp only [p]
    have : Real.exp (-(2 / 3) * z i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hz_nn i])
    linarith
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    dsimp only [p]; linarith [Real.exp_pos (-(2 / 3) * z i)]
  have h1mp : ∀ i, 1 - p i = Real.exp (-(2 / 3) * z i) := fun i => by dsimp only [p]; ring

  have havg : b * (domNum G : ℝ) - b * (∑ g : V, p g) ≤
      (∑ g : V, (a g : ℝ) * Real.exp (-(2 / 3) * z g)) +
      (∑ g : V, (a g : ℝ) * (4 - d g) * Real.exp (-(2 / 3) * (∑ i ∈ closedNbhd G g, z i))) := by
    have hsum_R : ∑ R : Finset V, prodProbSub p Finset.univ R * (b * ((domNum G : ℝ) - (R.card : ℝ))) ≤
        ∑ R : Finset V, prodProbSub p Finset.univ R *
          ((∑ g ∈ Finset.univ \ R, (a g : ℝ)) +
           (∑ g ∈ Finset.univ \ closedNbhdSet G R, (a g : ℝ) * (4 - d g))) :=
      Finset.sum_le_sum fun R _ =>
        mul_le_mul_of_nonneg_left (hdet R) (prodProbSub_nonneg hp0 hp1 _ R)
    have hL : ∑ R : Finset V, prodProbSub p Finset.univ R * (b * ((domNum G : ℝ) - (R.card : ℝ))) =
        b * (domNum G : ℝ) - b * (∑ g : V, p g) := by
      have h1 : ∀ R : Finset V,
          prodProbSub p Finset.univ R * (b * ((domNum G : ℝ) - (R.card : ℝ))) =
          b * (domNum G : ℝ) * prodProbSub p Finset.univ R - b * (prodProbSub p Finset.univ R * (R.card : ℝ)) :=
        fun R => by ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_prodProb_eq_one, sum_prodProb_card, mul_one]
    have hR1 : ∑ R : Finset V, prodProbSub p Finset.univ R * (∑ g ∈ Finset.univ \ R, (a g : ℝ)) =
        ∑ g : V, (a g : ℝ) * Real.exp (-(2 / 3) * z g) := by
      have h1 : ∀ R : Finset V,
          prodProbSub p Finset.univ R * (∑ g ∈ Finset.univ \ R, (a g : ℝ)) =
          ∑ g : V, (a g : ℝ) * (if Disjoint R {g} then prodProbSub p Finset.univ R else 0) := by
        intro R
        rw [Finset.mul_sum]
        have hfilt : (∑ g ∈ Finset.univ \ R, prodProbSub p Finset.univ R * (a g : ℝ)) =
            ∑ g : V, if g ∉ R then prodProbSub p Finset.univ R * (a g : ℝ) else 0 := by
          rw [← Finset.sum_filter]
          congr 1; ext g; simp [mem_sdiff]
        rw [hfilt]
        apply Finset.sum_congr rfl; intro g _
        simp only [Finset.disjoint_singleton_right]
        split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.mul_sum, sum_prodProb_disjoint_univ, Finset.prod_singleton, h1mp]
    have hR2 : ∑ R : Finset V, prodProbSub p Finset.univ R *
          (∑ g ∈ Finset.univ \ closedNbhdSet G R, (a g : ℝ) * (4 - d g)) =
        ∑ g : V, (a g : ℝ) * (4 - d g) * Real.exp (-(2 / 3) * (∑ i ∈ closedNbhd G g, z i)) := by
      have h1 : ∀ R : Finset V,
          prodProbSub p Finset.univ R *
            (∑ g ∈ Finset.univ \ closedNbhdSet G R, (a g : ℝ) * (4 - d g)) =
          ∑ g : V, (a g : ℝ) * (4 - d g) *
            (if Disjoint R (closedNbhd G g) then prodProbSub p Finset.univ R else 0) := by
        intro R
        rw [Finset.mul_sum]
        have hfilt : (∑ g ∈ Finset.univ \ closedNbhdSet G R, prodProbSub p Finset.univ R * ((a g : ℝ) * (4 - d g))) =
            ∑ g : V, if Disjoint R (closedNbhd G g) then prodProbSub p Finset.univ R * ((a g : ℝ) * (4 - d g)) else 0 := by
          rw [← Finset.sum_filter]
          congr 1; ext g
          simp only [mem_sdiff, mem_univ, true_and, mem_filter, mem_closedNbhdSet,
            Finset.disjoint_left, not_exists, not_and]
          constructor
          · intro h u huR hug; exact h u huR (mem_closedNbhd_comm.mp hug)
          · intro h u huR hgu; exact h huR (mem_closedNbhd_comm.mp hgu)
        rw [hfilt]
        apply Finset.sum_congr rfl; intro g _
        split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.mul_sum, sum_prodProb_disjoint_univ]
      congr 1
      simp_rw [h1mp]
      rw [← Real.exp_sum, Finset.mul_sum]
    have hR_split : ∑ R : Finset V, prodProbSub p Finset.univ R *
          ((∑ g ∈ Finset.univ \ R, (a g : ℝ)) +
           (∑ g ∈ Finset.univ \ closedNbhdSet G R, (a g : ℝ) * (4 - d g))) =
        (∑ R : Finset V, prodProbSub p Finset.univ R * (∑ g ∈ Finset.univ \ R, (a g : ℝ))) +
        (∑ R : Finset V, prodProbSub p Finset.univ R *
          (∑ g ∈ Finset.univ \ closedNbhdSet G R, (a g : ℝ) * (4 - d g))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hL, hR_split, hR1, hR2] at hsum_R
    exact hsum_R

  -- Step 3: Apply slope4_pointwise to every vertex g ∈ V
  have hfinal : b * (domNum G : ℝ) ≤ 4 * (∑ g : V, (a g : ℝ)) := by
    have hpt : ∀ g : V,
        b * p g + (a g : ℝ) * Real.exp (-(2 / 3) * z g) +
        (a g : ℝ) * (4 - d g) * Real.exp (-(2 / 3) * (∑ i ∈ closedNbhd G g, z i)) ≤
        4 * (a g : ℝ) := by
      intro g
      have hnb := hnbhd_sum g
      have hpw := slope4_pointwise (hz_nn g) (le_trans (le_max_left _ _) hnb)
        (le_trans (le_max_right _ _) hnb)
      have hmul := mul_le_mul_of_nonneg_left hpw hr_pos.le
      have ha_eq : (a g : ℝ) = r * z g := by dsimp only [z]; field_simp
      have hb_eq : b = 4 * r := by dsimp only [r]; ring
      dsimp only [p, d] at *
      rw [ha_eq, hb_eq]
      linarith
    have hsum_pt := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hpt g
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_pt
    linarith
  have hsum_D : ∑ g : V, (a g : ℝ) = (D.card : ℝ) := by exact_mod_cast sum_card_rowSlice D
  rw [hsum_D] at hfinal
  linarith

/-- Natural-number form of `vizing_four_bound`:
if `M ≤ 4|T| + |R_H(T)|` for all `T`, then `γ(G) * M ≤ 4 * γ(G □ H)`. -/
theorem vizing_four_bound (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (M : ℕ) (hM : ∀ T : Finset W, M ≤ 4 * T.card + (missedSet H T).card) :
    domNum G * M ≤ 4 * domNum (G □ H) := by
  have h := vizing_four_bound_real G H (M : ℝ) (fun T => by exact_mod_cast hM T)
  exact_mod_cast h


/-! ### Part 4: End-to-End Universal `11/12` Gap Bound and Bounded-Ratio / Regular Pairs -/

/-- **Universal Classical `11/12` Gap Bound (zero external cover hypotheses):**
For all finite simple graphs `G, H` and every fractional dominating function `x : W → ℝ` of `H`,
$$\gamma(G \square H) \ge \gamma(G)\left(\gamma(H) - \frac{11}{12}\sum_{w \in W} x(w)\right).$$ -/
theorem theorem3_eleven_twelfths (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {x : W → ℝ} (hx : IsFracDomReal H x) :
    (domNum G : ℝ) * ((domNum H : ℝ) - (11 / 12 : ℝ) * (∑ w : W, x w)) ≤
      (domNum (G □ H) : ℝ) := by
  by_cases hW : IsEmpty W
  · have hsum0 : ∑ w : W, x w = 0 := by simp
    have hdom0 : domNum H = 0 := by
      have hle := domNum_le_card_univ H
      have hc0 : Fintype.card W = 0 := Fintype.card_eq_zero
      omega
    rw [hsum0, hdom0]
    simp
  · rw [not_isEmpty_iff] at hW
    obtain ⟨w₀⟩ := hW
    have hΓ_pos : 0 < ∑ w : W, x w := by
      have h1 : (1 : ℝ) ≤ ∑ u ∈ closedNbhd H w₀, x u := hx.2 w₀
      have h2 : ∑ u ∈ closedNbhd H w₀, x u ≤ ∑ w : W, x w :=
        Finset.sum_le_univ_sum_of_nonneg hx.1
      linarith
    set Γ : ℝ := ∑ w : W, x w
    have hb : ∀ T : Finset W,
        4 * (domNum H : ℝ) - (11 / 3 : ℝ) * Γ ≤ 4 * (T.card : ℝ) + ((missedSet H T).card : ℝ) := by
      intro T
      have hT := domNum_le_add_coveringG H hx hΓ_pos T
      have h4 := four_mul_coveringG_sub_le (u := ((missedSet H T).card : ℝ) / Γ)
        (div_nonneg (Nat.cast_nonneg _) hΓ_pos.le)
      have hmul := mul_le_mul_of_nonneg_left h4 hΓ_pos.le
      have hsimp : Γ * (4 * coveringG (((missedSet H T).card : ℝ) / Γ) - ((missedSet H T).card : ℝ) / Γ) =
          4 * Γ * coveringG (((missedSet H T).card : ℝ) / Γ) - ((missedSet H T).card : ℝ) := by
        field_simp
      rw [hsimp] at hmul
      linarith
    have hfour := vizing_four_bound_real G H (4 * (domNum H : ℝ) - (11 / 3 : ℝ) * Γ) hb
    linarith

/-- Elementary degree-counting lower bound on `G □ H`:
$|V(G)|\,|V(H)| \le (\Delta_G + \Delta_H + 1)\,\gamma(G \square H)$. -/
theorem domNum_boxProd_ge_card_div (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (ΔG ΔH : ℕ) (hΔG : ∀ u, (openNbhd G u).card ≤ ΔG) (hΔH : ∀ v, (openNbhd H v).card ≤ ΔH) :
    Fintype.card V * Fintype.card W ≤ (ΔG + ΔH + 1) * domNum (G □ H) := by
  obtain ⟨D, hD, hDcard⟩ := exists_min_domSet (G □ H)
  rw [← hDcard]
  have hcov : (Finset.univ : Finset (V × W)).card ≤ ∑ x ∈ D, (closedNbhd (G □ H) x).card :=
    (card_le_card hD).trans Finset.card_biUnion_le
  have hdeg : ∀ x : V × W, (closedNbhd (G □ H) x).card ≤ ΔG + ΔH + 1 := by
    rintro ⟨g, h⟩
    rw [card_closedNbhd]
    have hopen : (openNbhd (G □ H) (g, h)).card = (openNbhd G g).card + (openNbhd H h).card := by
      have := sum_openNbhd_boxProd G H (fun _ => (1 : ℕ)) g h
      simpa using this
    rw [hopen]
    have := hΔG g
    have := hΔH h
    omega
  have hsum : ∑ x ∈ D, (closedNbhd (G □ H) x).card ≤ D.card * (ΔG + ΔH + 1) := by
    calc ∑ x ∈ D, (closedNbhd (G □ H) x).card
        ≤ ∑ _x ∈ D, (ΔG + ΔH + 1) := Finset.sum_le_sum fun x _ => hdeg x
      _ = D.card * (ΔG + ΔH + 1) := by simp
  have huniv : (Finset.univ : Finset (V × W)).card = Fintype.card V * Fintype.card W := by
    simp [Fintype.card_prod]
  rw [huniv] at hcov
  linarith


/-- **Bounded-Ratio Classical Vizing Pairs (zero external cover hypotheses):**
Let $a = \delta(G) + 1 \le b = \delta(H) + 1$, $\Delta(G) + 1 \le \kappa a$,
$\Delta(H) + 1 \le \kappa b$ with $\kappa \ge 1$. Then:
(a) $\gamma(G \square H) \ge \left(1 - \frac{11}{6}\frac{\kappa G(\kappa a)}{a}\right)\gamma(G)\gamma(H)$;
(b) if $G(\kappa a)\,G(\kappa b) \le \frac{ab}{\kappa(a+b)-1}$, exact Vizing $\gamma(G)\gamma(H) \le \gamma(G \square H)$ holds. -/
theorem theorem4_general [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (δG δH ΔG ΔH : ℕ) (κ : ℝ)
    (hδG : ∀ u : V, δG ≤ (openNbhd G u).card)
    (hδH : ∀ v : W, δH ≤ (openNbhd H v).card)
    (hΔG : ∀ u : V, (openNbhd G u).card ≤ ΔG)
    (hΔH : ∀ v : W, (openNbhd H v).card ≤ ΔH)
    (hδ_le : δG ≤ δH) (hκ : 1 ≤ κ)
    (hΔG_le : ((ΔG + 1 : ℕ) : ℝ) ≤ κ * ((δG + 1 : ℕ) : ℝ))
    (hΔH_le : ((ΔH + 1 : ℕ) : ℝ) ≤ κ * ((δH + 1 : ℕ) : ℝ)) :
    let a : ℝ := ((δG + 1 : ℕ) : ℝ)
    let b : ℝ := ((δH + 1 : ℕ) : ℝ)
    (1 - (11 / 6 : ℝ) * κ * coveringG (κ * a) / a) * (domNum G : ℝ) * (domNum H : ℝ) ≤
        (domNum (G □ H) : ℝ) ∧
      (coveringG (κ * a) * coveringG (κ * b) ≤ a * b / (κ * (a + b) - 1) →
        domNum G * domNum H ≤ domNum (G □ H)) := by
  intro a b
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; exact_mod_cast Nat.add_le_add_right hδ_le 1
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  -- Construct uniform fractional dominating functions xG ≡ 1/a and xH ≡ 1/b
  let xG : V → ℝ := fun _ => 1 / a
  let xH : W → ℝ := fun _ => 1 / b
  have hxG : IsFracDomReal G xG := by
    refine ⟨fun _ => by dsimp only [xG]; positivity, fun u => ?_⟩
    simp only [xG, Finset.sum_const, nsmul_eq_mul, mul_one_div, card_closedNbhd]
    rw [one_le_div ha]
    dsimp only [a]
    exact_mod_cast Nat.add_le_add_right (hδG u) 1
  have hxH : IsFracDomReal H xH := by
    refine ⟨fun _ => by dsimp only [xH]; positivity, fun v => ?_⟩
    simp only [xH, Finset.sum_const, nsmul_eq_mul, mul_one_div, card_closedNbhd]
    rw [one_le_div hb_pos]
    dsimp only [b]
    exact_mod_cast Nat.add_le_add_right (hδH v) 1
  have hΓG_eq : ∑ u : V, xG u = (Fintype.card V : ℝ) / a := by simp [xG, div_eq_mul_inv]
  have hΓH_eq : ∑ v : W, xH v = (Fintype.card W : ℝ) / b := by simp [xH, div_eq_mul_inv]
  set ΓG : ℝ := (Fintype.card V : ℝ) / a
  set ΓH : ℝ := (Fintype.card W : ℝ) / b
  have hΓG_pos : 0 < ΓG := div_pos hV_pos ha
  have hΓH_pos : 0 < ΓH := div_pos hW_pos hb_pos
  -- Derive γ(G) ≤ ΓG * G(κ a) and γ(H) ≤ ΓH * G(κ b) directly from the Cover Lemma
  have hPG : (domNum G : ℝ) ≤ ΓG * coveringG (κ * a) := by
    have h1 := domNum_le_coveringG_of_fracDom G hxG (by rw [hΓG_eq]; exact hΓG_pos)
    rw [hΓG_eq] at h1
    have harg : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) / a) = a := by
      field_simp [ne_of_gt ha, ne_of_gt hV_pos]
    rw [harg] at h1
    have hmono : coveringG a ≤ coveringG (κ * a) := coveringG_mono ha.le (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hmono hΓG_pos.le)
  have hPH : (domNum H : ℝ) ≤ ΓH * coveringG (κ * b) := by
    have h1 := domNum_le_coveringG_of_fracDom H hxH (by rw [hΓH_eq]; exact hΓH_pos)
    rw [hΓH_eq] at h1
    have harg : (Fintype.card W : ℝ) / ((Fintype.card W : ℝ) / b) = b := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hW_pos]
    rw [harg] at h1
    have hmono : coveringG b ≤ coveringG (κ * b) := coveringG_mono hb_pos.le (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hmono hΓH_pos.le)
  have hden_pos : 0 < κ * (a + b) - 1 := by
    have : (1 : ℝ) ≤ ((ΔG + 1 : ℕ) : ℝ) := by norm_cast; omega
    nlinarith
  have hΔsum_le : ((ΔG + ΔH + 1 : ℕ) : ℝ) ≤ κ * (a + b) - 1 := by
    have : ((ΔG + ΔH + 1 : ℕ) : ℝ) = ((ΔG + 1 : ℕ) : ℝ) + ((ΔH + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    linarith
  have hcard_box : (Fintype.card V : ℝ) * (Fintype.card W : ℝ) ≤
      (κ * (a + b) - 1) * (domNum (G □ H) : ℝ) := by
    have hnat : (Fintype.card V : ℝ) * (Fintype.card W : ℝ) ≤
        ((ΔG + ΔH + 1 : ℕ) : ℝ) * (domNum (G □ H) : ℝ) := by
      exact_mod_cast domNum_boxProd_ge_card_div G H ΔG ΔH hΔG hΔH
    nlinarith [Nat.cast_nonneg (α := ℝ) (domNum (G □ H))]
  have hX_box : (a * b / (κ * (a + b) - 1)) * ΓG * ΓH ≤ (domNum (G □ H) : ℝ) := by
    have hprod : a * b * ΓG * ΓH = (Fintype.card V : ℝ) * (Fintype.card W : ℝ) := by
      dsimp only [ΓG, ΓH]; field_simp [ne_of_gt ha, ne_of_gt hb_pos]
    have hfin : a * b * ΓG * ΓH ≤ (κ * (a + b) - 1) * (domNum (G □ H) : ℝ) := by linarith
    have hdiv := (div_le_iff₀ hden_pos).mpr
      (by linarith : a * b * ΓG * ΓH ≤ (domNum (G □ H) : ℝ) * (κ * (a + b) - 1))
    calc (a * b / (κ * (a + b) - 1)) * ΓG * ΓH
        = (a * b * ΓG * ΓH) / (κ * (a + b) - 1) := by ring
      _ ≤ (domNum (G □ H) : ℝ) := hdiv
  set X : ℝ := a * b / (κ * (a + b) - 1)
  have hX_ge : a / (2 * κ) ≤ X := by
    dsimp only [X]
    rw [div_le_div_iff₀ (by linarith) hden_pos]
    nlinarith
  have hGpos : (0 : ℝ) < (domNum G : ℝ) := by exact_mod_cast domNum_pos G
  have hHpos : (0 : ℝ) < (domNum H : ℝ) := by exact_mod_cast domNum_pos H
  have hGκa_pos : 0 < coveringG (κ * a) := by
    have : 0 < ΓG * coveringG (κ * a) := lt_of_lt_of_le hGpos hPG
    nlinarith
  constructor
  · by_cases hcase : (domNum G : ℝ) * (domNum H : ℝ) ≤ X * ΓG * ΓH
    · have hsub_le : (1 - (11 / 6 : ℝ) * κ * coveringG (κ * a) / a) ≤ 1 := by
        have : 0 ≤ (11 / 6 : ℝ) * κ * coveringG (κ * a) / a := by positivity
        linarith
      have hprod_nn : 0 ≤ (domNum G : ℝ) * (domNum H : ℝ) := by positivity
      have h1 : (1 - (11 / 6 : ℝ) * κ * coveringG (κ * a) / a) * (domNum G : ℝ) * (domNum H : ℝ) ≤
          (domNum G : ℝ) * (domNum H : ℝ) := by nlinarith
      exact h1.trans (hcase.trans hX_box)
    · push Not at hcase
      have hthm3 := theorem3_eleven_twelfths G H hxH
      rw [hΓH_eq] at hthm3
      have hPH_gt : X * ΓH < coveringG (κ * a) * (domNum H : ℝ) := by
        have h1 : X * ΓG * ΓH < (ΓG * coveringG (κ * a)) * (domNum H : ℝ) := by
          have := mul_le_mul_of_nonneg_right hPG hHpos.le
          linarith
        nlinarith [hΓG_pos]
      have hΓH_bound : ΓH ≤ (2 * κ * coveringG (κ * a) / a) * (domNum H : ℝ) := by
        have h1 : (a / (2 * κ)) * ΓH ≤ coveringG (κ * a) * (domNum H : ℝ) := by
          nlinarith [hX_ge, hΓH_pos]
        have h2 : a * ΓH ≤ (2 * κ) * coveringG (κ * a) * (domNum H : ℝ) := by
          have h2κ : (0 : ℝ) < 2 * κ := by linarith
          have hmul := mul_le_mul_of_nonneg_left h1 h2κ.le
          have hsimp : (2 * κ) * (a / (2 * κ) * ΓH) = a * ΓH := by field_simp
          linarith
        rw [show (2 * κ * coveringG (κ * a) / a) * (domNum H : ℝ) =
            ((2 * κ) * coveringG (κ * a) * (domNum H : ℝ)) / a by ring]
        rwa [le_div_iff₀ ha, mul_comm]
      have hstep : (1 - (11 / 6 : ℝ) * κ * coveringG (κ * a) / a) * (domNum H : ℝ) ≤
          (domNum H : ℝ) - (11 / 12 : ℝ) * ΓH := by
        have h11 : (11 / 12 : ℝ) * ΓH ≤ (11 / 6 : ℝ) * κ * coveringG (κ * a) / a * (domNum H : ℝ) := by
          calc (11 / 12 : ℝ) * ΓH
              ≤ (11 / 12 : ℝ) * (2 * κ * coveringG (κ * a) / a * (domNum H : ℝ)) :=
                mul_le_mul_of_nonneg_left hΓH_bound (by norm_num)
            _ = (11 / 6 : ℝ) * κ * coveringG (κ * a) / a * (domNum H : ℝ) := by ring
        linarith
      nlinarith [hGpos]
  · intro hexact
    have hprod : (domNum G : ℝ) * (domNum H : ℝ) ≤ (ΓG * coveringG (κ * a)) * (ΓH * coveringG (κ * b)) :=
      mul_le_mul hPG hPH hHpos.le (mul_nonneg hΓG_pos.le hGκa_pos.le)
    have hcomb : (ΓG * coveringG (κ * a)) * (ΓH * coveringG (κ * b)) ≤ X * ΓG * ΓH := by
      have : (ΓG * coveringG (κ * a)) * (ΓH * coveringG (κ * b)) =
          (coveringG (κ * a) * coveringG (κ * b)) * (ΓG * ΓH) := by ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_right hexact (mul_pos hΓG_pos hΓH_pos).le
      linarith
    have hfin : (domNum G : ℝ) * (domNum H : ℝ) ≤ (domNum (G □ H) : ℝ) :=
      (hprod.trans hcomb).trans hX_box
    exact_mod_cast hfin

/-- Elementary induction: for every integer $d \ge 27$,
$(H_{d+1} - \frac{1}{6})^2 (2d + 1) \le (d + 1)^2$. -/
theorem harmonic_sq_le_regular_ge_27 {d : ℕ} (hd : 27 ≤ d) :
    (harmonic (d + 1) - 1 / 6) ^ 2 * ((2 * d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
  -- Stronger equivalent form via sqrt: harmonic (d + 1) - 1/6 ≤ (d + 1) / √(2d + 1)
  have hsqrt : ∀ k : ℕ, 27 ≤ k →
      harmonic (k + 1) - 1 / 6 ≤ ((k + 1 : ℕ) : ℝ) / Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      -- Exact rational check at d = 27: (H_28 - 1/6)^2 * 55 ≤ 28^2 = 784
      have hpos : (0 : ℝ) < Real.sqrt ((2 * 27 + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      rw [le_div_iff₀ hpos]
      have hnn : 0 ≤ harmonic 28 - 1 / 6 := by
        simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      have hsq : (harmonic 28 - 1 / 6) ^ 2 * (55 : ℝ) ≤ (28 : ℝ) ^ 2 := by
        simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
      have hsq' : ((harmonic 28 - 1 / 6) * Real.sqrt ((2 * 27 + 1 : ℕ) : ℝ)) ^ 2 ≤ ((27 + 1 : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        norm_num at hsq ⊢
        linarith
      nlinarith [sq_nonneg ((harmonic 28 - 1 / 6) * Real.sqrt ((2 * 27 + 1 : ℕ) : ℝ) - ((27 + 1 : ℕ) : ℝ)),
        mul_nonneg hnn hpos.le]
    | succ k hk ih =>
      rw [harmonic_succ]
      have hk_r : (27 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      set s1 : ℝ := Real.sqrt ((2 * k + 1 : ℕ) : ℝ)
      set s2 : ℝ := Real.sqrt ((2 * (k + 1) + 1 : ℕ) : ℝ)
      have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by positivity)
      have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by positivity)
      have hs1_sq : s1 ^ 2 = 2 * (k : ℝ) + 1 := by
        dsimp only [s1]; rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hs2_sq : s2 ^ 2 = 2 * (k : ℝ) + 3 := by
        dsimp only [s2]; rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      -- Step A: s1 ≤ (k + 2) / 3 (since 9(2k + 1) ≤ (k + 2)^2 for k ≥ 27)
      have hs1_le : s1 ≤ ((k : ℝ) + 2) / 3 := by
        nlinarith [hs1_sq, hs1_pos]
      -- Step B: (k + 2) * s1 ≥ (k + 4/3) * s2 (square both sides: (2/3)k^2 + (4/9)k - 4/3 > 0)
      have hcmp : ((k : ℝ) + 4 / 3) * s2 ≤ ((k : ℝ) + 2) * s1 := by
        have hsq_diff : (((k : ℝ) + 4 / 3) * s2) ^ 2 ≤ (((k : ℝ) + 2) * s1) ^ 2 := by
          rw [mul_pow, mul_pow, hs1_sq, hs2_sq]
          nlinarith
        have hnn1 : 0 ≤ ((k : ℝ) + 4 / 3) * s2 := by positivity
        have hnn2 : 0 ≤ ((k : ℝ) + 2) * s1 := by positivity
        nlinarith [sq_nonneg (((k : ℝ) + 2) * s1 - ((k : ℝ) + 4 / 3) * s2)]
      -- Step C: Combine into (k + 1)/s1 + 1/(k + 2) ≤ (k + 2)/s2
      have hstep : ((k + 1 : ℕ) : ℝ) / s1 + 1 / ((k + 1 + 1 : ℕ) : ℝ) ≤
          ((k + 1 + 1 : ℕ) : ℝ) / s2 := by
        have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
        push_cast
        have hk11 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
        rw [hk11]
        have hcomb : (((k : ℝ) + 1) * ((k : ℝ) + 2) + s1) * s2 ≤ ((k : ℝ) + 2) ^ 2 * s1 := by
          have h1 : ((k : ℝ) + 1) * ((k : ℝ) + 2) + s1 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 4 / 3) := by
            linarith
          have h2 : (((k : ℝ) + 1) * ((k : ℝ) + 2) + s1) * s2 ≤
              ((k : ℝ) + 2) * (((k : ℝ) + 4 / 3) * s2) := by
            nlinarith [hs2_pos]
          nlinarith [hk2_pos]
        rw [div_add_div _ _ hs1_pos.ne' hk2_pos.ne',
          div_le_div_iff₀ (mul_pos hs1_pos hk2_pos) hs2_pos]
        linarith
      linarith
  have h1 := hsqrt d hd
  have hnn : 0 ≤ harmonic (d + 1) - 1 / 6 := by
    have h2 : (2 : ℕ) ≤ d + 1 := by omega
    have hge : harmonic 2 ≤ harmonic (d + 1) := by
      unfold harmonic
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h2)
      intro j _ _; positivity
    have h2_val : harmonic 2 = 3 / 2 := by
      simp [harmonic, Finset.sum_range_succ]; norm_num
    linarith
  have hpos : (0 : ℝ) < Real.sqrt ((2 * d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hpos] at h1
  have hsq : ((harmonic (d + 1) - 1 / 6) * Real.sqrt ((2 * d + 1 : ℕ) : ℝ)) ^ 2 ≤
      ((d + 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hnn hpos.le) h1 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  exact hsq


/-- **Exact Vizing Inequality for All $d$-Regular Pairs with $d \ge 27$ (zero external hypotheses):**
For every pair of $d$-regular finite graphs `G, H` with $d \ge 27$,
$$\gamma(G)\,\gamma(H) \le \gamma(G \square H).$$ -/
theorem theorem4_regular_ge_27 [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (d : ℕ) (hd : 27 ≤ d)
    (hG_reg : ∀ u : V, (openNbhd G u).card = d)
    (hH_reg : ∀ v : W, (openNbhd H v).card = d) :
    domNum G * domNum H ≤ domNum (G □ H) := by
  have hmain := (theorem4_general G H d d d d 1
    (fun u => (hG_reg u).ge) (fun v => (hH_reg v).ge)
    (fun u => (hG_reg u).le) (fun v => (hH_reg v).le)
    le_rfl le_rfl (by linarith) (by linarith)).2
  apply hmain
  rw [one_mul, coveringG_nat_ge_two (by omega)]
  have hsq := harmonic_sq_le_regular_ge_27 hd
  have hden_pos : (0 : ℝ) < 1 * (((d + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ)) - 1 := by
    push_cast; linarith
  rw [le_div_iff₀ hden_pos]
  have hden_eq : 1 * (((d + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ)) - 1 = ((2 * d + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hden_eq]
  nlinarith

end DominationProducts
