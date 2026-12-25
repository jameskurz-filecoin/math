module

public import BHK2.Defs

/-!
# Reduction Lemma for $\theta_T(H) \ge \gamma_H(T)$

Formalizes the exact Reduction Lemma used in the girth-$\ge 6$ planar discharging proof
of $\theta_T(H) \ge \gamma_H(T)$:
if $R \subseteq V(H)$, $K = H - R$ satisfies $\theta_S(K) \ge \gamma_K(S)$ for every
target subset $S \subseteq V(K)$, and there is a finite probability distribution
$(\mathrm{prob}, B)$ over subsets dominating $T \cap R$ together with weights $z \ge 0$
supported on $T \cap R$ satisfying the four local reduction inequalities (1)–(4),
then there exists $y \in \mathcal{Y}(H, T)$ with $\sum_v y_v \ge \gamma_H(T)$.
-/

@[expose] public section

namespace BHK2

open Finset

variable {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]

/-- Vertices of the reduced graph $K = H - R$. -/
abbrev OutsideVert (R : Finset W) := { v : W // v ∉ R }

/-- Induced subgraph $K = H - R$ on `OutsideVert R`. -/
def inducedMinus (H : SimpleGraph W) (R : Finset W) : SimpleGraph (OutsideVert R) :=
  H.induce { v : W | v ∉ R }

instance (H : SimpleGraph W) [DecidableRel H.Adj] (R : Finset W) :
    DecidableRel (inducedMinus H R).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj u.1 v.1))

/-- Probability $P_p = \Pr[p \in B]$ that an outside vertex $p$ is chosen in $B$. -/
def probChosen (prob : ι → ℝ) (B : ι → Finset W) (p : W) : ℝ :=
  ∑ i : ι, if p ∈ B i then prob i else 0

/-- Probability $Y_p = \Pr[p \notin B \land (B \cap R) \cap N_H(p) = \emptyset]$ that
an outside vertex $p$ is neither in $B$ nor dominated by $B \cap R$. -/
def probUnseen (H : SimpleGraph W) [DecidableRel H.Adj]
    (prob : ι → ℝ) (B : ι → Finset W) (R : Finset W) (p : W) : ℝ :=
  ∑ i : ι, if p ∉ B i ∧ Disjoint (B i ∩ R) (openNbhd H p) then prob i else 0

/-- **Theorem 4 (Reduction Lemma for $\theta_T(H) \ge \gamma_H(T)$):**
Let $R \subseteq V(H)$, $K = H - R$, and suppose that for every $S \subseteq V(K)$
there exists $y_S \in \mathcal{Y}(K, S)$ with $\sum y_S \ge \gamma_K(S)$.
Given a finite probability distribution `(prob, B)` where every `B i` dominates `T ∩ R`,
and weights `z : W → ℝ` nonnegative and supported on `T ∩ R` satisfying:
1. $z(N_H(p) \cap R) \le 2 P_p$ for every $p \notin R$;
2. $z(N_H[v] \cap R) + \sum_{p \in N_H(v) \setminus R} Y_p \le 2$ for every $v \in R$;
3. $z_v + \frac{1}{4}\bigl(z(N_H(v) \cap R) + \sum_{p \in N_H(v) \setminus R} Y_p\bigr) \le 1$ for every $v \in R$;
4. $\sum_{v \in R} z_v \ge \mathbb{E}[|B|]$,

there exists $y \in \mathcal{Y}(H, T)$ with $\sum_{v \in V(H)} y_v \ge \gamma_H(T)$. -/
theorem theta_reduction_lemma (H : SimpleGraph W) [DecidableRel H.Adj]
    (T R : Finset W)
    (hK : ∀ S : Finset (OutsideVert R),
      ∃ yS : OutsideVert R → ℝ,
        IsThetaFeasible (inducedMinus H R) S yS ∧
        (domNumTarget (inducedMinus H R) S : ℝ) ≤ ∑ u : OutsideVert R, yS u)
    (prob : ι → ℝ) (hprob_nn : ∀ i, 0 ≤ prob i) (hprob_sum : ∑ i : ι, prob i = 1)
    (B : ι → Finset W) (hB_cov : ∀ i : ι, Covers H (B i) (T ∩ R))
    (z : W → ℝ) (hz_nn : ∀ v, 0 ≤ z v) (hz_supp : ∀ v, v ∉ T ∩ R → z v = 0)
    (h1 : ∀ p : W, p ∉ R →
      ∑ v ∈ openNbhd H p ∩ R, z v ≤ 2 * probChosen prob B p)
    (h2 : ∀ v ∈ R,
      z v + (∑ u ∈ openNbhd H v ∩ R, z u) +
        (∑ p ∈ openNbhd H v \ R, probUnseen H prob B R p) ≤ 2)
    (h3 : ∀ v ∈ R,
      z v + (1 / 4 : ℝ) * ((∑ u ∈ openNbhd H v ∩ R, z u) +
        (∑ p ∈ openNbhd H v \ R, probUnseen H prob B R p)) ≤ 1)
    (h4 : ∑ i : ι, prob i * ((B i).card : ℝ) ≤ ∑ v ∈ R, z v) :
    ∃ y : W → ℝ, IsThetaFeasible H T y ∧ (domNumTarget H T : ℝ) ≤ ∑ v : W, y v := by
  let K := inducedMinus H R
  -- Residual target set S_B(i) = {u ∈ V(K) | u.1 ∈ T \ closedNbhdSet H (B i)}
  let SB : ι → Finset (OutsideVert R) := fun i =>
    Finset.univ.filter (fun u : OutsideVert R => u.1 ∈ T ∧ u.1 ∉ closedNbhdSet H (B i))
  -- For each i, γ_K(S_B(i)) + |B i| ≥ γ_H(T)
  have hgamma_sub : ∀ i : ι,
      domNumTarget H T ≤ domNumTarget K (SB i) + (B i).card := by
    intro i
    obtain ⟨DK, hDK_cov, hDK_card⟩ := exists_min_domTarget K (SB i)
    let D : Finset W := B i ∪ DK.image Subtype.val
    have hD_cov : Covers H D T := by
      intro v hvT
      rw [mem_closedNbhdSet]
      by_cases hvB : v ∈ closedNbhdSet H (B i)
      · obtain ⟨b, hb, hcov⟩ := mem_closedNbhdSet.mp hvB
        exact ⟨b, mem_union_left _ hb, hcov⟩
      · have hv_notR : v ∉ R := by
          intro hvR
          exact hvB (hB_cov i (mem_inter.mpr ⟨hvT, hvR⟩))
        have hvSB : (⟨v, hv_notR⟩ : OutsideVert R) ∈ SB i :=
          mem_filter.mpr ⟨mem_univ _, hvT, hvB⟩
        obtain ⟨d, hd, hcov⟩ := mem_closedNbhdSet.mp (hDK_cov hvSB)
        refine ⟨d.1, mem_union_right _ (mem_image_of_mem Subtype.val hd), ?_⟩
        rw [mem_closedNbhd] at hcov ⊢
        rcases hcov with heq | hadj
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr hadj
    calc domNumTarget H T
        ≤ D.card := domNumTarget_le_card hD_cov
      _ ≤ (B i).card + (DK.image Subtype.val).card := card_union_le _ _
      _ ≤ (B i).card + DK.card := Nat.add_le_add_left card_image_le _
      _ = domNumTarget K (SB i) + (B i).card := by omega
  -- Choose feasible yB i ∈ Y(K, SB i) with mass ≥ γ_K(SB i)
  choose yB hyB_feas hyB_mass using fun i => hK (SB i)
  -- Define y : W → ℝ as z on R and E[yB] on K
  let y : W → ℝ := fun v =>
    if hv : v ∈ R then z v else ∑ i : ι, prob i * yB i ⟨v, hv⟩
  -- Helper: openNbhd in K corresponds to openNbhd H p \ R
  have hsum_nbhd_K : ∀ (p : OutsideVert R) (f : OutsideVert R → ℝ),
      ∑ u ∈ openNbhd K p, f u =
        ∑ q ∈ openNbhd H p.1 \ R,
          if hq : q ∈ R then 0 else f ⟨q, hq⟩ := by
    intro p f
    refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_sdiff, mem_openNbhd]
      exact ⟨(mem_openNbhd (G := K)).mp hu, u.2⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.ext h
    · intro q hq
      rw [mem_sdiff, mem_openNbhd] at hq
      exact ⟨⟨q, hq.2⟩, mem_openNbhd.mpr hq.1, rfl⟩
    · intro u _
      simp [u.2]
  -- Helper: sum of y over openNbhd H v \ R equals E[∑_{q} yB i q]
  have hy_out : ∀ q : W, (hq : q ∉ R) → y q = ∑ i : ι, prob i * yB i ⟨q, hq⟩ := by
    intro q hq; simp [y, hq]
  have hy_in : ∀ v : W, v ∈ R → y v = z v := by
    intro v hv; simp [y, hv]
  -- Key bound for outside vertex p: y_p ≤ Y_p
  have hy_le_unseen : ∀ p : W, (hp : p ∉ R) → y p ≤ probUnseen H prob B R p := by
    intro p hp
    rw [hy_out p hp, probUnseen]
    apply Finset.sum_le_sum
    intro i _
    have hnn_p : 0 ≤ prob i := hprob_nn i
    by_cases hcond : p ∉ B i ∧ Disjoint (B i ∩ R) (openNbhd H p)
    · simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte]
      have hy_le1 : yB i ⟨p, hp⟩ ≤ 1 := by
        have hA := (hyB_feas i).condA ⟨p, hp⟩
        have hsum_nn : 0 ≤ ∑ u ∈ openNbhd K ⟨p, hp⟩, yB i u :=
          Finset.sum_nonneg (fun u _ => (hyB_feas i).nonneg u)
        linarith
      nlinarith
    · simp only [hcond, ↓reduceIte]
      have hp_cov : p ∈ closedNbhdSet H (B i) := by
        by_cases hpB : p ∈ B i
        · exact subset_closedNbhdSet H (B i) hpB
        · have hnotdisj : ¬ Disjoint (B i ∩ R) (openNbhd H p) := fun hd => hcond ⟨hpB, hd⟩
          rw [Finset.not_disjoint_iff] at hnotdisj
          rcases hnotdisj with ⟨b, hbBR, hbN⟩
          exact mem_closedNbhdSet.mpr
            ⟨b, (mem_inter.mp hbBR).1, mem_closedNbhd.mpr (Or.inr ((H.adj_comm _ _).mp (mem_openNbhd.mp hbN)))⟩
      have hp_notSB : (⟨p, hp⟩ : OutsideVert R) ∉ SB i := by
        simp [SB, hp_cov]
      rw [(hyB_feas i).supp ⟨p, hp⟩ hp_notSB, mul_zero]
  refine ⟨y, ?_, ?_⟩
  · -- Verify IsThetaFeasible H T y
    refine { nonneg := ?_, supp := ?_, condA := ?_, condB := ?_ }
    · intro v
      by_cases hv : v ∈ R
      · rw [hy_in v hv]; exact hz_nn v
      · rw [hy_out v hv]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hprob_nn i) ((hyB_feas i).nonneg _))
    · intro v hvT
      by_cases hv : v ∈ R
      · rw [hy_in v hv]
        exact hz_supp v (fun h => hvT (mem_inter.mp h).1)
      · rw [hy_out v hv]
        apply Finset.sum_eq_zero
        intro i _
        have hnotSB : (⟨v, hv⟩ : OutsideVert R) ∉ SB i := by simp [SB, hvT]
        rw [(hyB_feas i).supp _ hnotSB, mul_zero]
    · -- Condition (a) at every vertex u : W
      intro u
      have hnbhd :
          ∑ v ∈ openNbhd H u, y v =
            (∑ v ∈ openNbhd H u ∩ R, z v) + (∑ p ∈ openNbhd H u \ R, y p) := by
        calc ∑ v ∈ openNbhd H u, y v
            = ∑ v ∈ (openNbhd H u \ R) ∪ (openNbhd H u ∩ R), y v := by
                rw [sdiff_union_inter]
          _ = (∑ p ∈ openNbhd H u \ R, y p) + (∑ v ∈ openNbhd H u ∩ R, y v) :=
                Finset.sum_union (disjoint_sdiff_inter (openNbhd H u) R)
          _ = (∑ v ∈ openNbhd H u ∩ R, z v) + (∑ p ∈ openNbhd H u \ R, y p) := by
                rw [add_comm]
                congr 1
                exact Finset.sum_congr rfl (fun v hv => hy_in v (mem_inter.mp hv).2)
      rw [hnbhd]
      by_cases hu : u ∈ R
      · -- u ∈ R: use hy_le_unseen and h3
        rw [hy_in u hu]
        have hout_le : ∑ p ∈ openNbhd H u \ R, y p ≤
            ∑ p ∈ openNbhd H u \ R, probUnseen H prob B R p :=
          Finset.sum_le_sum (fun p hp => hy_le_unseen p (mem_sdiff.mp hp).2)
        linarith [h3 u hu]
      · -- u ∉ R: average over i and use h1
        let pu : OutsideVert R := ⟨u, hu⟩
        have hout_eq : ∑ p ∈ openNbhd H u \ R, y p =
            ∑ i : ι, prob i * ∑ q ∈ openNbhd K pu, yB i q := by
          calc ∑ p ∈ openNbhd H u \ R, y p
              = ∑ p ∈ openNbhd H u \ R, if hp : p ∈ R then 0 else
                  ∑ i : ι, prob i * yB i ⟨p, hp⟩ := by
                  apply Finset.sum_congr rfl
                  intro p hp
                  have hpR : p ∉ R := (mem_sdiff.mp hp).2
                  simp [y, hpR]
            _ = ∑ q ∈ openNbhd K pu, ∑ i : ι, prob i * yB i q :=
                  (hsum_nbhd_K pu (fun q => ∑ i : ι, prob i * yB i q)).symm
            _ = ∑ i : ι, ∑ q ∈ openNbhd K pu, prob i * yB i q := Finset.sum_comm
            _ = ∑ i : ι, prob i * ∑ q ∈ openNbhd K pu, yB i q := by
                  apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
        rw [hy_out u hu, hout_eq]
        -- Combine K-part inside expectation over i
        have hKpart :
            (∑ i : ι, prob i * yB i pu) +
              (1 / 4 : ℝ) * (∑ i : ι, prob i * ∑ q ∈ openNbhd K pu, yB i q) =
            ∑ i : ι, prob i * (yB i pu + (1 / 4 : ℝ) * ∑ q ∈ openNbhd K pu, yB i q) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        -- Pointwise bound on each i:
        -- 0 if u ∈ B i; ≤ 1/2 if u ∉ B i and B i ∩ R meets N(u); ≤ 1 otherwise
        have hpoint : ∀ i : ι,
            prob i * (yB i pu + (1 / 4 : ℝ) * ∑ q ∈ openNbhd K pu, yB i q) ≤
              (if u ∉ B i ∧ Disjoint (B i ∩ R) (openNbhd H u) then prob i else 0) +
              (1 / 2 : ℝ) *
                (if u ∉ B i ∧ ¬ Disjoint (B i ∩ R) (openNbhd H u) then prob i else 0) := by
          intro i
          have hp_nn : 0 ≤ prob i := hprob_nn i
          by_cases huB : u ∈ B i
          · -- u ∈ B i => yB i = 0 on N_K[u]
            have hyu0 : yB i pu = 0 := by
              apply (hyB_feas i).supp pu
              simp [SB, pu, subset_closedNbhdSet H (B i) huB]
            have hysum0 : ∑ q ∈ openNbhd K pu, yB i q = 0 := by
              apply Finset.sum_eq_zero
              intro q hq
              apply (hyB_feas i).supp q
              have hq_cov : q.1 ∈ closedNbhdSet H (B i) :=
                mem_closedNbhdSet.mpr ⟨u, huB, mem_closedNbhd.mpr (Or.inr ((mem_openNbhd (G := K)).mp hq))⟩
              simp [SB, hq_cov]
            simp [huB, hyu0, hysum0]
          · by_cases hdisj : Disjoint (B i ∩ R) (openNbhd H u)
            · simp only [huB, not_false_eq_true, hdisj, and_self, ↓reduceIte, not_true_eq_false,
                and_false, mul_zero, add_zero]
              have hA := (hyB_feas i).condA pu
              nlinarith
            · simp only [huB, not_false_eq_true, hdisj, and_false, ↓reduceIte, not_false_eq_true,
                and_self, zero_add]
              -- B i ∩ R meets N_H(u), so u ∈ closedNbhdSet H (B i), so yB i pu = 0
              have hu_cov : u ∈ closedNbhdSet H (B i) := by
                rw [Finset.not_disjoint_iff] at hdisj
                rcases hdisj with ⟨b, hbBR, hbN⟩
                exact mem_closedNbhdSet.mpr
                  ⟨b, (mem_inter.mp hbBR).1,
                   mem_closedNbhd.mpr (Or.inr ((H.adj_comm _ _).mp (mem_openNbhd.mp hbN)))⟩
              have hyu0 : yB i pu = 0 := by
                apply (hyB_feas i).supp pu
                simp [SB, pu, hu_cov]
              have hB := (hyB_feas i).condB pu
              rw [hyu0, zero_add] at hB ⊢
              nlinarith
        have hsum_part :
            ∑ i : ι, ((if u ∉ B i ∧ Disjoint (B i ∩ R) (openNbhd H u) then prob i else 0) +
              (1 / 2 : ℝ) *
                (if u ∉ B i ∧ ¬ Disjoint (B i ∩ R) (openNbhd H u) then prob i else 0)) +
              (1 / 2 : ℝ) * probChosen prob B u ≤ 1 := by
          have hprob_part :
              ∑ i : ι, ((if u ∉ B i ∧ Disjoint (B i ∩ R) (openNbhd H u) then prob i else 0) +
                (if u ∉ B i ∧ ¬ Disjoint (B i ∩ R) (openNbhd H u) then prob i else 0) +
                (if u ∈ B i then prob i else 0)) = 1 := by
            rw [← hprob_sum]
            apply Finset.sum_congr rfl
            intro i _
            by_cases huB : u ∈ B i
            · simp [huB]
            · by_cases hd : Disjoint (B i ∩ R) (openNbhd H u) <;> simp [huB, hd]
          have hnn_mid :
              0 ≤ ∑ i : ι,
                if u ∉ B i ∧ ¬ Disjoint (B i ∩ R) (openNbhd H u) then prob i else 0 :=
            Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact hprob_nn i; exact le_rfl])
          have hnn_B : 0 ≤ probChosen prob B u :=
            Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact hprob_nn i; exact le_rfl])
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hprob_part ⊢
          unfold probChosen at hnn_B ⊢
          linarith
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
        have h1u := h1 u hu
        linarith
    · -- Condition (b) at every vertex u : W
      intro u
      have hnbhd :
          ∑ v ∈ openNbhd H u, y v =
            (∑ v ∈ openNbhd H u ∩ R, z v) + (∑ p ∈ openNbhd H u \ R, y p) := by
        calc ∑ v ∈ openNbhd H u, y v
            = ∑ v ∈ (openNbhd H u \ R) ∪ (openNbhd H u ∩ R), y v := by
                rw [sdiff_union_inter]
          _ = (∑ p ∈ openNbhd H u \ R, y p) + (∑ v ∈ openNbhd H u ∩ R, y v) :=
                Finset.sum_union (disjoint_sdiff_inter (openNbhd H u) R)
          _ = (∑ v ∈ openNbhd H u ∩ R, z v) + (∑ p ∈ openNbhd H u \ R, y p) := by
                rw [add_comm]
                congr 1
                exact Finset.sum_congr rfl (fun v hv => hy_in v (mem_inter.mp hv).2)
      rw [hnbhd]
      by_cases hu : u ∈ R
      · rw [hy_in u hu]
        have hout_le : ∑ p ∈ openNbhd H u \ R, y p ≤
            ∑ p ∈ openNbhd H u \ R, probUnseen H prob B R p :=
          Finset.sum_le_sum (fun p hp => hy_le_unseen p (mem_sdiff.mp hp).2)
        linarith [h2 u hu]
      · let pu : OutsideVert R := ⟨u, hu⟩
        have hout_eq : ∑ p ∈ openNbhd H u \ R, y p =
            ∑ i : ι, prob i * ∑ q ∈ openNbhd K pu, yB i q := by
          calc ∑ p ∈ openNbhd H u \ R, y p
              = ∑ p ∈ openNbhd H u \ R, if hp : p ∈ R then 0 else
                  ∑ i : ι, prob i * yB i ⟨p, hp⟩ := by
                  apply Finset.sum_congr rfl
                  intro p hp
                  have hpR : p ∉ R := (mem_sdiff.mp hp).2
                  simp [y, hpR]
            _ = ∑ q ∈ openNbhd K pu, ∑ i : ι, prob i * yB i q :=
                  (hsum_nbhd_K pu (fun q => ∑ i : ι, prob i * yB i q)).symm
            _ = ∑ i : ι, ∑ q ∈ openNbhd K pu, prob i * yB i q := Finset.sum_comm
            _ = ∑ i : ι, prob i * ∑ q ∈ openNbhd K pu, yB i q := by
                  apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
        rw [hy_out u hu, hout_eq]
        have hKpart :
            (∑ i : ι, prob i * yB i pu) + (∑ i : ι, prob i * ∑ q ∈ openNbhd K pu, yB i q) =
            ∑ i : ι, prob i * (yB i pu + ∑ q ∈ openNbhd K pu, yB i q) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        have hpoint : ∀ i : ι,
            prob i * (yB i pu + ∑ q ∈ openNbhd K pu, yB i q) ≤
              2 * (if u ∉ B i then prob i else 0) := by
          intro i
          have hp_nn : 0 ≤ prob i := hprob_nn i
          by_cases huB : u ∈ B i
          · have hyu0 : yB i pu = 0 := by
              apply (hyB_feas i).supp pu
              simp [SB, pu, subset_closedNbhdSet H (B i) huB]
            have hysum0 : ∑ q ∈ openNbhd K pu, yB i q = 0 := by
              apply Finset.sum_eq_zero
              intro q hq
              apply (hyB_feas i).supp q
              have hq_cov : q.1 ∈ closedNbhdSet H (B i) :=
                mem_closedNbhdSet.mpr ⟨u, huB, mem_closedNbhd.mpr (Or.inr ((mem_openNbhd (G := K)).mp hq))⟩
              simp [SB, hq_cov]
            simp [huB, hyu0, hysum0]
          · simp only [huB, not_false_eq_true, ↓reduceIte]
            have hB := (hyB_feas i).condB pu
            nlinarith
        have hprob_split :
            (∑ i : ι, if u ∉ B i then prob i else 0) + probChosen prob B u = 1 := by
          unfold probChosen
          rw [← Finset.sum_add_distrib, ← hprob_sum]
          apply Finset.sum_congr rfl
          intro i _
          by_cases huB : u ∈ B i <;> simp [huB]
        have hsum_le :
            ∑ i : ι, prob i * (yB i pu + ∑ q ∈ openNbhd K pu, yB i q) ≤
              2 * ∑ i : ι, if u ∉ B i then prob i else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun i _ => hpoint i)
        have h1u := h1 u hu
        linarith
  · -- Total weight: ∑ v, y v ≥ domNumTarget H T
    have hsplit_all :
        ∑ v : W, y v = (∑ v ∈ R, z v) + ∑ u : OutsideVert R, ∑ i : ι, prob i * yB i u := by
      have h1_part : ∑ v : W, y v = (∑ v ∈ R, y v) + (∑ v ∈ Finset.univ \ R, y v) := by
        rw [← Finset.sum_union disjoint_sdiff]
        congr 1; ext v; simp
      rw [h1_part]
      congr 1
      · exact Finset.sum_congr rfl (fun v hv => hy_in v hv)
      · symm
        refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
        · intro u _; exact mem_sdiff.mpr ⟨mem_univ _, u.2⟩
        · intro u₁ _ u₂ _ h; exact Subtype.ext h
        · intro v hv; exact ⟨⟨v, (mem_sdiff.mp hv).2⟩, mem_univ _, rfl⟩
        · intro u _; exact (hy_out u.1 u.2).symm
    rw [hsplit_all, Finset.sum_comm]
    have hK_exp :
        ∑ i : ι, prob i * ((domNumTarget H T : ℝ) - ((B i).card : ℝ)) ≤
          ∑ i : ι, ∑ u : OutsideVert R, prob i * yB i u := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hprob_nn i)
      have hnat : (domNumTarget H T : ℝ) ≤ (domNumTarget K (SB i) : ℝ) + ((B i).card : ℝ) := by
        exact_mod_cast hgamma_sub i
      linarith [hyB_mass i]
    have hexp_eval :
        ∑ i : ι, prob i * ((domNumTarget H T : ℝ) - ((B i).card : ℝ)) =
          (domNumTarget H T : ℝ) - ∑ i : ι, prob i * ((B i).card : ℝ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hprob_sum, one_mul]
    linarith

end BHK2
