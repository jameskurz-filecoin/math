module

public import BHK2.Defs
public import Mathlib.Data.Finset.Sort

/-!
# Universal Max-Domination Rounding

For *any* finite simple graph `H`, target set `T ⊆ V(H)`, and vertex weights
`w : V(H) → [0, 1]` satisfying
$$w_t + \max_{u \in N_H(t)} w_u \ge 1 \qquad (\forall t \in T),$$
there exists an explicit family of half-open intervals $I_v = [l_v, r_v) \subseteq [0, 1)$
of length $r_v - l_v = w_v$ such that $D(U) = \{v : U \in I_v\}$ dominates $T$ for every
$U \in [0, 1)$.

Integrating over the finite partition induced by the endpoints $\{0, 1\} \cup \{l_v, r_v\}$
proves without any measure theory that for every vertex cost function $c : V(H) \to \mathbb{R}$,
there exists a dominating set $D$ of $T$ with
$$\sum_{v \in D} c_v \le \sum_{v \in V(H)} c_v w_v.$$
-/

@[expose] public section

namespace BHK2

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Explicit half-open intervals $I_v = [l_v, r_v) \subseteq [0, 1)$ of length $w_v$
whose threshold sets $D(U) = \{v : l_v \le U < r_v\}$ dominate $T$ for every $U \in [0, 1)$. -/
theorem exists_maxDom_intervals (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (w : W → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1)
    (hdom : ∀ t ∈ T, 1 ≤ w t ∨ ∃ u ∈ openNbhd H t, 1 ≤ w t + w u) :
    ∃ l r : W → ℝ,
      (∀ v, 0 ≤ l v ∧ l v ≤ r v ∧ r v ≤ 1) ∧
      (∀ v, r v - l v = w v) ∧
      (∀ U : ℝ, 0 ≤ U → U < 1 →
        Covers H (Finset.univ.filter (fun v => l v ≤ U ∧ U < r v)) T) := by
  classical
  let B : Finset W := Finset.univ.filter (fun v => (1 / 2 : ℝ) ≤ w v)
  obtain ⟨B1, hB1_sub, hB1_ind, hB1_max⟩ := exists_maximal_indep H B
  let isRight : W → Prop := fun v =>
    if v ∈ B1 then False
    else if v ∈ B then True
    else ∃ u ∈ openNbhd H v, u ∈ B1 ∧ 1 - w v ≤ w u
  let l : W → ℝ := fun v => if isRight v then 1 - w v else 0
  let r : W → ℝ := fun v => if isRight v then 1 else w v
  refine ⟨l, r, ?_, ?_, ?_⟩
  · intro v
    dsimp only [l, r]
    split_ifs <;> constructor <;> [linarith [hw1 v]; constructor <;> linarith [hw0 v, hw1 v];
      exact le_rfl; constructor <;> linarith [hw0 v, hw1 v]]
  · intro v
    dsimp only [l, r]
    split_ifs <;> ring
  · intro U hU0 hU1 t ht
    rw [mem_closedNbhdSet]
    by_cases htB : t ∈ B
    · have hwt : (1 / 2 : ℝ) ≤ w t := (mem_filter.mp htB).2
      by_cases htB1 : t ∈ B1
      · -- Case 3: t ∈ B1, so I_t = [0, w_t)
        have hnotR_t : ¬ isRight t := by simp [isRight, htB1]
        have hlt : l t = 0 := by simp [l, hnotR_t]
        have hrt : r t = w t := by simp [r, hnotR_t]
        by_cases hU_in : U < w t
        · exact ⟨t, mem_filter.mpr ⟨mem_univ t, by linarith, by linarith⟩,
            self_mem_closedNbhd H t⟩
        · push Not at hU_in
          by_cases hnbB : ∃ u ∈ openNbhd H t, u ∈ B
          · rcases hnbB with ⟨u, huN, huB⟩
            have hwu : (1 / 2 : ℝ) ≤ w u := (mem_filter.mp huB).2
            have hu_notB1 : u ∉ B1 := fun huB1 => hB1_ind t htB1 u huB1 (mem_openNbhd.mp huN)
            have hR_u : isRight u := by simp [isRight, hu_notB1, huB]
            have hlu : l u = 1 - w u := by simp [l, hR_u]
            have hru : r u = 1 := by simp [r, hR_u]
            refine ⟨u, mem_filter.mpr ⟨mem_univ u, by linarith, by linarith⟩,
              mem_closedNbhd.mpr (Or.inr ((H.adj_comm _ _).mp (mem_openNbhd.mp huN)))⟩
          · push Not at hnbB
            have hwt_lt1 : w t < 1 := by linarith
            rcases hdom t ht with h1 | ⟨u, huN, hsum⟩
            · linarith
            · have hu_notB : u ∉ B := hnbB u huN
              have hu_notB1 : u ∉ B1 := fun hu1 => hu_notB (hB1_sub hu1)
              have hR_u : isRight u := by
                simp only [isRight, hu_notB1, hu_notB, ↓reduceIte]
                exact ⟨t, mem_openNbhd.mpr ((H.adj_comm _ _).mp (mem_openNbhd.mp huN)), htB1, by linarith⟩
              have hlu : l u = 1 - w u := by simp [l, hR_u]
              have hru : r u = 1 := by simp [r, hR_u]
              refine ⟨u, mem_filter.mpr ⟨mem_univ u, by linarith, by linarith⟩,
                mem_closedNbhd.mpr (Or.inr ((H.adj_comm _ _).mp (mem_openNbhd.mp huN)))⟩
      · -- Case 2: t ∈ B \ B1 (B2), so I_t = [1 - w_t, 1) and t has a neighbor u ∈ B1
        have hR_t : isRight t := by simp [isRight, htB1, htB]
        have hlt : l t = 1 - w t := by simp [l, hR_t]
        have hrt : r t = 1 := by simp [r, hR_t]
        obtain ⟨u, huB1, hadj⟩ := hB1_max t htB htB1
        have hwu : (1 / 2 : ℝ) ≤ w u := (mem_filter.mp (hB1_sub huB1)).2
        have hnotR_u : ¬ isRight u := by simp [isRight, huB1]
        have hlu : l u = 0 := by simp [l, hnotR_u]
        have hru : r u = w u := by simp [r, hnotR_u]
        by_cases hU_half : U < 1 / 2
        · refine ⟨u, mem_filter.mpr ⟨mem_univ u, by linarith, by linarith⟩,
            mem_closedNbhd.mpr (Or.inr ((H.adj_comm _ _).mp hadj))⟩
        · exact ⟨t, mem_filter.mpr ⟨mem_univ t, by linarith, by linarith⟩,
            self_mem_closedNbhd H t⟩
    · -- Case 1: t ∉ B (w_t < 1/2)
      have hwt_lt : w t < 1 / 2 := by
        have : ¬ (1 / 2 : ℝ) ≤ w t := fun h => htB (mem_filter.mpr ⟨mem_univ t, h⟩)
        linarith
      have ht_notB1 : t ∉ B1 := fun h => htB (hB1_sub h)
      by_cases hex1 : ∃ u ∈ openNbhd H t, u ∈ B1 ∧ 1 - w t ≤ w u
      · rcases hex1 with ⟨u, huN, huB1, hwu⟩
        have hR_t : isRight t := by
          simp only [isRight, ht_notB1, htB, ↓reduceIte]
          exact ⟨u, huN, huB1, hwu⟩
        have hnotR_u : ¬ isRight u := by simp [isRight, huB1]
        have hlt : l t = 1 - w t := by simp [l, hR_t]
        have hrt : r t = 1 := by simp [r, hR_t]
        have hlu : l u = 0 := by simp [l, hnotR_u]
        have hru : r u = w u := by simp [r, hnotR_u]
        by_cases hU_in : U < w u
        · refine ⟨u, mem_filter.mpr ⟨mem_univ u, by linarith, by linarith⟩,
            mem_closedNbhd.mpr (Or.inr ((H.adj_comm _ _).mp (mem_openNbhd.mp huN)))⟩
        · exact ⟨t, mem_filter.mpr ⟨mem_univ t, by linarith, by linarith⟩,
            self_mem_closedNbhd H t⟩
      · have hnotR_t : ¬ isRight t := by
          simp only [isRight, ht_notB1, htB, ↓reduceIte]
          exact hex1
        have hlt : l t = 0 := by simp [l, hnotR_t]
        have hrt : r t = w t := by simp [r, hnotR_t]
        rcases hdom t ht with h1 | ⟨u, huN, hsum⟩
        · linarith
        · have hwu_ge : (1 / 2 : ℝ) ≤ w u := by linarith
          have huB : u ∈ B := mem_filter.mpr ⟨mem_univ u, hwu_ge⟩
          have hu_notB1 : u ∉ B1 := fun huB1 => hex1 ⟨u, huN, huB1, by linarith⟩
          have hR_u : isRight u := by simp [isRight, hu_notB1, huB]
          have hlu : l u = 1 - w u := by simp [l, hR_u]
          have hru : r u = 1 := by simp [r, hR_u]
          by_cases hU_in : U < w t
          · exact ⟨t, mem_filter.mpr ⟨mem_univ t, by linarith, by linarith⟩,
              self_mem_closedNbhd H t⟩
          · refine ⟨u, mem_filter.mpr ⟨mem_univ u, by linarith, by linarith⟩,
              mem_closedNbhd.mpr (Or.inr ((H.adj_comm _ _).mp (mem_openNbhd.mp huN)))⟩

/-! ### Finite-Partition Integration over `[0, 1)` -/

/-- Sum of `f a b` over adjacent pairs `(a, b)` in a list `xs`. -/
private def segSum (f : ℝ → ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => f a b + segSum f (b :: rest)

private lemma segSum_le_segSum {f g : ℝ → ℝ → ℝ} :
    ∀ xs : List ℝ, (∀ a b, a ∈ xs → b ∈ xs → f a b ≤ g a b) → segSum f xs ≤ segSum g xs
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: b :: rest, h => by
    simp only [segSum]
    have hab : f a b ≤ g a b := h a b (by simp) (by simp)
    have hrest : segSum f (b :: rest) ≤ segSum g (b :: rest) :=
      segSum_le_segSum (b :: rest) (fun x y hx hy => h x y (List.mem_cons_of_mem a hx)
        (List.mem_cons_of_mem a hy))
    linarith

private lemma segSum_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ → ℝ) :
    ∀ xs : List ℝ, segSum (fun a b => ∑ x ∈ s, f x a b) xs =
      ∑ x ∈ s, segSum (f x) xs
  | [] => by simp [segSum]
  | [_] => by simp [segSum]
  | a :: b :: rest => by
    simp only [segSum, segSum_sum s f (b :: rest), Finset.sum_add_distrib]

private lemma segSum_mul_left (c : ℝ) (f : ℝ → ℝ → ℝ) :
    ∀ xs : List ℝ, segSum (fun a b => c * f a b) xs = c * segSum f xs
  | [] => by simp [segSum]
  | [_] => by simp [segSum]
  | a :: b :: rest => by
    simp only [segSum, segSum_mul_left c f (b :: rest), mul_add]

/-- If `xs` is sorted and every element is `≥ r`, then no midpoint `(a+b)/2` lies below `r`. -/
private lemma segSum_indicator_eq_zero_of_le_all {l r : ℝ} :
    ∀ xs : List ℝ, xs.Pairwise (· ≤ ·) → (∀ x ∈ xs, r ≤ x) →
      segSum (fun a b => if a < b ∧ l ≤ (a + b) / 2 ∧ (a + b) / 2 < r then b - a else 0) xs = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, hpw, hall => by
    simp only [segSum]
    have ha : r ≤ a := hall a (by simp)
    have hb : r ≤ b := hall b (by simp)
    have hnot : ¬ (a < b ∧ l ≤ (a + b) / 2 ∧ (a + b) / 2 < r) := by
      rintro ⟨_, _, hlt⟩; linarith
    simp only [hnot, ↓reduceIte, zero_add]
    exact segSum_indicator_eq_zero_of_le_all (b :: rest) (List.pairwise_cons.mp hpw).2
      (fun x hx => hall x (List.mem_cons_of_mem a hx))

/-- Exact telescoping identity: on any sorted list `xs` containing both `l` and `r` (`l ≤ r`),
the lengths of subintervals whose midpoint lies in `[l, r)` sum to exactly `r - l`. -/
private lemma segSum_indicator_eq_sub {l r : ℝ} :
    ∀ xs : List ℝ, xs.Pairwise (· ≤ ·) → l ≤ r → l ∈ xs → r ∈ xs →
      segSum (fun a b => if a < b ∧ l ≤ (a + b) / 2 ∧ (a + b) / 2 < r then b - a else 0) xs =
        r - l
  | [], _, _, hl, _ => by simp at hl
  | [a], _, hlr, hl, hr => by
    simp only [List.mem_singleton] at hl hr
    subst hl; subst hr
    simp [segSum]
  | a :: b :: rest, hpw, hlr, hl, hr => by
    have hpw_cons := List.pairwise_cons.mp hpw
    have hab_le : a ≤ b := hpw_cons.1 b (by simp)
    have hpw_tail : (b :: rest).Pairwise (· ≤ ·) := hpw_cons.2
    have htail_ge_b : ∀ x ∈ b :: rest, b ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpw_tail).1 x hx'
    simp only [segSum]
    by_cases heq : a = b
    · subst heq
      have hnot : ¬ (a < a ∧ l ≤ (a + a) / 2 ∧ (a + a) / 2 < r) := fun h => lt_irrefl a h.1
      simp only [hnot, ↓reduceIte, zero_add]
      have hl' : l ∈ a :: rest := by
        rcases List.mem_cons.mp hl with rfl | h
        · exact List.mem_cons_self
        · exact h
      have hr' : r ∈ a :: rest := by
        rcases List.mem_cons.mp hr with rfl | h
        · exact List.mem_cons_self
        · exact h
      exact segSum_indicator_eq_sub (a :: rest) hpw_tail hlr hl' hr'
    · have hab_lt : a < b := lt_of_le_of_ne hab_le heq
      rcases List.mem_cons.mp hl with rfl | hl_tail
      · rcases List.mem_cons.mp hr with hreq | hr_tail
        · -- l = a and r = a
          subst hreq
          have h0 : (if r < b ∧ r ≤ (r + b) / 2 ∧ (r + b) / 2 < r then b - r else 0) = 0 := by
            have hnot : ¬ (r < b ∧ r ≤ (r + b) / 2 ∧ (r + b) / 2 < r) := by
              rintro ⟨_, _, h⟩; linarith
            simp [hnot]
          rw [h0, zero_add, sub_self]
          exact segSum_indicator_eq_zero_of_le_all (b :: rest) hpw_tail
            (fun x hx => le_trans hab_le (htail_ge_b x hx))
        · -- l = a and r ∈ b :: rest, so b ≤ r
          have hbr : b ≤ r := htail_ge_b r hr_tail
          have h1 : (if l < b ∧ l ≤ (l + b) / 2 ∧ (l + b) / 2 < r then b - l else 0) = b - l := by
            have hcond : l < b ∧ l ≤ (l + b) / 2 ∧ (l + b) / 2 < r :=
              ⟨hab_lt, by linarith, by linarith⟩
            simp [hcond]
          rw [h1]
          have hrec := segSum_indicator_eq_sub (l := b) (r := r) (b :: rest) hpw_tail hbr
            List.mem_cons_self hr_tail
          -- On b :: rest, any midpoint (x+y)/2 satisfies (x+y)/2 ≥ b > l, so l and b agree!
          have hcongr :
              segSum (fun x y => if x < y ∧ l ≤ (x + y) / 2 ∧ (x + y) / 2 < r then y - x else 0)
                (b :: rest) =
              segSum (fun x y => if x < y ∧ b ≤ (x + y) / 2 ∧ (x + y) / 2 < r then y - x else 0)
                (b :: rest) := by
            apply le_antisymm
            · apply segSum_le_segSum; intro x y hx hy
              have hxb := htail_ge_b x hx; have hyb := htail_ge_b y hy
              by_cases hxy : x < y <;> by_cases hlt : (x + y) / 2 < r
              · have hc1 : x < y ∧ l ≤ (x + y) / 2 ∧ (x + y) / 2 < r := ⟨hxy, by linarith, hlt⟩
                have hc2 : x < y ∧ b ≤ (x + y) / 2 ∧ (x + y) / 2 < r := ⟨hxy, by linarith, hlt⟩
                simp [hc1, hc2]
              · simp [hxy, hlt]
              · simp [hxy]
              · simp [hxy]
            · apply segSum_le_segSum; intro x y hx hy
              have hxb := htail_ge_b x hx; have hyb := htail_ge_b y hy
              by_cases hxy : x < y <;> by_cases hlt : (x + y) / 2 < r
              · have hc1 : x < y ∧ l ≤ (x + y) / 2 ∧ (x + y) / 2 < r := ⟨hxy, by linarith, hlt⟩
                have hc2 : x < y ∧ b ≤ (x + y) / 2 ∧ (x + y) / 2 < r := ⟨hxy, by linarith, hlt⟩
                simp [hc1, hc2]
              · simp [hxy, hlt]
              · simp [hxy]
              · simp [hxy]
          rw [hcongr, hrec]
          ring
      · -- l ∈ b :: rest, so b ≤ l ≤ r, hence r ∈ b :: rest
        have hbl : b ≤ l := htail_ge_b l hl_tail
        have hr_tail : r ∈ b :: rest := by
          rcases List.mem_cons.mp hr with rfl | h
          · linarith
          · exact h
        have hnot : ¬ (a < b ∧ l ≤ (a + b) / 2 ∧ (a + b) / 2 < r) := by
          rintro ⟨_, hge, _⟩; linarith
        simp only [hnot, ↓reduceIte, zero_add]
        exact segSum_indicator_eq_sub (b :: rest) hpw_tail hlr hl_tail hr_tail

/-- **Theorem 6 (Universal Max-Domination Rounding):**
For every finite simple graph `H`, target set `T ⊆ V(H)`, vertex weights `w : V(H) → [0, 1]`
satisfying $w_t + \max_{u \in N_H(t)} w_u \ge 1$ for all $t \in T$, and arbitrary vertex costs
`c : V(H) → ℝ`, there exists a dominating set `D` of `T` with
$$\sum_{v \in D} c_v \le \sum_{v \in V(H)} c_v w_v.$$ -/
theorem universal_maxDom_rounding (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (w : W → ℝ) (c : W → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1)
    (hdom : ∀ t ∈ T, 1 ≤ w t ∨ ∃ u ∈ openNbhd H t, 1 ≤ w t + w u) :
    ∃ D : Finset W, Covers H D T ∧ ∑ v ∈ D, c v ≤ ∑ v : W, c v * w v := by
  classical
  obtain ⟨l, r, hbounds, hlen, hcov⟩ := exists_maxDom_intervals H T w hw0 hw1 hdom
  -- Pick a minimum-cost dominating set D* of T
  let doms : Finset (Finset W) := Finset.univ.filter (fun D => Covers H D T)
  have hdoms_ne : doms.Nonempty := ⟨T, mem_filter.mpr ⟨mem_univ T, covers_self H T⟩⟩
  obtain ⟨Dstar, hDstar_mem, hDstar_min⟩ :=
    Finset.exists_min_image doms (fun D => ∑ v ∈ D, c v) hdoms_ne
  have hDstar_cov : Covers H Dstar T := (mem_filter.mp hDstar_mem).2
  refine ⟨Dstar, hDstar_cov, ?_⟩
  let M : ℝ := ∑ v ∈ Dstar, c v
  -- Sort the finite set of all endpoints {0, 1} ∪ {l v} ∪ {r v}
  let pts : Finset ℝ := ({0, 1} : Finset ℝ) ∪ Finset.univ.image l ∪ Finset.univ.image r
  let xs : List ℝ := pts.sort (· ≤ ·)
  have hpw : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
  have hmem_xs : ∀ x : ℝ, x ∈ xs ↔ x ∈ pts := fun x => Finset.mem_sort (· ≤ ·)
  have h0_xs : (0 : ℝ) ∈ xs := (hmem_xs 0).mpr (by simp [pts])
  have h1_xs : (1 : ℝ) ∈ xs := (hmem_xs 1).mpr (by simp [pts])
  have hpts_bounds : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rw [hmem_xs] at hx
    simp only [pts, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hx
    rcases hx with ((rfl | rfl) | ⟨v, rfl⟩) | ⟨v, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hbounds v).1, le_trans (hbounds v).2.1 (hbounds v).2.2⟩
    · exact ⟨le_trans (hbounds v).1 (hbounds v).2.1, (hbounds v).2.2⟩
  -- For any a, b ∈ xs, M * indicator_[0,1)(mid) ≤ ∑ v, c v * indicator_[l v, r v)(mid)
  have hstep :
      segSum (fun a b => M * (if a < b ∧ (0 : ℝ) ≤ (a + b) / 2 ∧ (a + b) / 2 < 1 then b - a else 0)) xs ≤
      segSum (fun a b => ∑ v : W, c v *
        (if a < b ∧ l v ≤ (a + b) / 2 ∧ (a + b) / 2 < r v then b - a else 0)) xs := by
    apply segSum_le_segSum
    intro a b ha hb
    by_cases hab : a < b
    · have ha_bd := hpts_bounds a ha
      have hb_bd := hpts_bounds b hb
      let U : ℝ := (a + b) / 2
      have hU0 : 0 ≤ U := by dsimp only [U]; linarith
      have hU1 : U < 1 := by dsimp only [U]; linarith
      have h01 : (if a < b ∧ (0 : ℝ) ≤ (a + b) / 2 ∧ (a + b) / 2 < 1 then b - a else 0) = b - a := by
        have hcond01 : a < b ∧ (0 : ℝ) ≤ (a + b) / 2 ∧ (a + b) / 2 < 1 := ⟨hab, hU0, hU1⟩
        simp [hcond01]
      rw [h01]
      let DU : Finset W := Finset.univ.filter (fun v => l v ≤ U ∧ U < r v)
      have hDU_cov : Covers H DU T := hcov U hU0 hU1
      have hM_le : M ≤ ∑ v ∈ DU, c v :=
        hDstar_min DU (mem_filter.mpr ⟨mem_univ DU, hDU_cov⟩)
      have hrhs :
          (∑ v : W, c v * (if a < b ∧ l v ≤ (a + b) / 2 ∧ (a + b) / 2 < r v then b - a else 0)) =
          (∑ v ∈ DU, c v) * (b - a) := by
        rw [Finset.sum_mul]
        calc ∑ v : W, c v * (if a < b ∧ l v ≤ (a + b) / 2 ∧ (a + b) / 2 < r v then b - a else 0)
            = ∑ v : W, if l v ≤ U ∧ U < r v then c v * (b - a) else 0 := by
                apply Finset.sum_congr rfl; intro v _
                by_cases hv : l v ≤ U ∧ U < r v
                · have hc : a < b ∧ l v ≤ (a + b) / 2 ∧ (a + b) / 2 < r v := ⟨hab, hv⟩
                  simp [hc, hv]
                · have hnc : ¬ (a < b ∧ l v ≤ (a + b) / 2 ∧ (a + b) / 2 < r v) := by
                    intro h; exact hv h.2
                  simp [hnc, hv]
          _ = ∑ v ∈ DU, c v * (b - a) := by rw [← Finset.sum_filter]
      rw [hrhs]
      nlinarith
    · simp [hab]
  rw [segSum_mul_left, segSum_indicator_eq_sub xs hpw zero_le_one h0_xs h1_xs, sub_zero, mul_one,
      segSum_sum] at hstep
  have hrhs_eq :
      (∑ v : W, segSum (fun a b => c v *
        (if a < b ∧ l v ≤ (a + b) / 2 ∧ (a + b) / 2 < r v then b - a else 0)) xs) =
      ∑ v : W, c v * w v := by
    apply Finset.sum_congr rfl
    intro v _
    have hlv_xs : l v ∈ xs := (hmem_xs (l v)).mpr (by simp [pts])
    have hrv_xs : r v ∈ xs := (hmem_xs (r v)).mpr (by simp [pts])
    rw [segSum_mul_left, segSum_indicator_eq_sub xs hpw (hbounds v).2.1 hlv_xs hrv_xs, hlen v]
  rwa [hrhs_eq] at hstep

/-- Unweighted corollary of Universal Max-Domination Rounding:
$\gamma_H(T) \le \sum_{v \in V(H)} w_v$. -/
theorem domNumTarget_le_of_maxDom (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Finset W) (w : W → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∀ v, w v ≤ 1)
    (hdom : ∀ t ∈ T, 1 ≤ w t ∨ ∃ u ∈ openNbhd H t, 1 ≤ w t + w u) :
    (domNumTarget H T : ℝ) ≤ ∑ v : W, w v := by
  obtain ⟨D, hD_cov, hD_le⟩ := universal_maxDom_rounding H T w (fun _ => 1) hw0 hw1 hdom
  have h1 : (domNumTarget H T : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast domNumTarget_le_card hD_cov
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hD_le
  linarith

end BHK2
