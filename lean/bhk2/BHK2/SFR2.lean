module

public import BHK2.Defs

/-!
# Set-Level Server Fair Reception Theorem (`SFR₂`)

Proves `twoDom_boxProd_ge_sfr2`: for all finite simple graphs `G, H` and every
feasible `SFR₂` scheme `(μ, o, σ)` on `H`,
$$\left(\sum_{S \subseteq V(H)} \mu(S)\right) \gamma(G) \le \gamma_{\{2\}}(G \square H).$$
-/

@[expose] public section

namespace BHK2

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Greedy common-neighbor pairing on a subset `T ⊆ V(G)`:
produces a dominating set `D` for `T \ P` and a lonely subset `P ⊆ T` such that
`2 |D| + |P| ≤ |T|` and no vertex of `G` has two distinct neighbors in `P`. -/
lemma lonely_pairing (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    ∃ D P : Finset V, P ⊆ T ∧ Covers G D (T \ P) ∧ 2 * D.card + P.card ≤ T.card ∧
      ∀ c : V, ∀ p₁ ∈ P, ∀ p₂ ∈ P, G.Adj c p₁ → G.Adj c p₂ → p₁ = p₂ := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hpair : ∃ c : V, ∃ p₁ ∈ T, ∃ p₂ ∈ T, p₁ ≠ p₂ ∧ G.Adj c p₁ ∧ G.Adj c p₂
    · rcases hpair with ⟨c, p₁, hp₁, p₂, hp₂, hne, hadj₁, hadj₂⟩
      let T' : Finset V := (T.erase p₁).erase p₂
      have hp₂' : p₂ ∈ T.erase p₁ := mem_erase.mpr ⟨hne.symm, hp₂⟩
      have hcard₁ : (T.erase p₁).card + 1 = T.card := by
        rw [card_erase_of_mem hp₁]
        have := card_pos.mpr ⟨p₁, hp₁⟩
        omega
      have hcard₂ : T'.card + 1 = (T.erase p₁).card := by
        rw [card_erase_of_mem hp₂']
        have := card_pos.mpr ⟨p₂, hp₂'⟩
        omega
      have hlt : T'.card < n := by omega
      obtain ⟨D', P', hP'sub, hCov', hbd', huniq'⟩ := ih T'.card hlt T' rfl
      refine ⟨insert c D', P', ?_, ?_, ?_, huniq'⟩
      · exact hP'sub.trans ((erase_subset _ _).trans (erase_subset _ _))
      · intro v hv
        rw [mem_sdiff] at hv
        rw [mem_closedNbhdSet]
        by_cases hv1 : v = p₁
        · subst hv1
          exact ⟨c, mem_insert_self c D', mem_closedNbhd.mpr (Or.inr hadj₁)⟩
        · by_cases hv2 : v = p₂
          · subst hv2
            exact ⟨c, mem_insert_self c D', mem_closedNbhd.mpr (Or.inr hadj₂)⟩
          · have hvT' : v ∈ T' \ P' := by
              rw [mem_sdiff]
              refine ⟨?_, hv.2⟩
              exact mem_erase.mpr ⟨hv2, mem_erase.mpr ⟨hv1, hv.1⟩⟩
            obtain ⟨d, hd, hcov⟩ := mem_closedNbhdSet.mp (hCov' hvT')
            exact ⟨d, mem_insert_of_mem hd, hcov⟩
      · have hcardD : (insert c D').card ≤ D'.card + 1 := card_insert_le c D'
        omega
    · push Not at hpair
      refine ⟨∅, T, Subset.rfl, ?_, by simp [hcard], ?_⟩
      · intro v hv
        simp at hv
      · intro c p₁ hp₁ p₂ hp₂ hadj₁ hadj₂
        by_contra hne
        exact hpair c p₁ hp₁ p₂ hp₂ hne hadj₁ hadj₂

/-- Key helper: if `0 < d ≤ ∑_{c ∈ N} a_c`, then `1 ≤ ∑_{c ∈ N} min(1, a_c / d)`. -/
private lemma one_le_sum_min_div {α : Type*} (s : Finset α) (a : α → ℕ) (d : ℕ)
    (hd : 0 < d) (hsum : d ≤ ∑ c ∈ s, a c) :
    (1 : ℝ) ≤ ∑ c ∈ s, min (1 : ℝ) ((a c : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hex : ∃ c ∈ s, (1 : ℝ) ≤ (a c : ℝ) / (d : ℝ)
  · rcases hex with ⟨c₀, hc₀, hge⟩
    calc (1 : ℝ)
        = min (1 : ℝ) ((a c₀ : ℝ) / (d : ℝ)) := (min_eq_left hge).symm
      _ ≤ ∑ c ∈ s, min (1 : ℝ) ((a c : ℝ) / (d : ℝ)) := by
          apply Finset.single_le_sum (f := fun c => min (1 : ℝ) ((a c : ℝ) / (d : ℝ))) _ hc₀
          intro c _
          exact le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hd_pos.le)
  · push Not at hex
    have heq : ∑ c ∈ s, min (1 : ℝ) ((a c : ℝ) / (d : ℝ)) =
        (∑ c ∈ s, (a c : ℝ)) / (d : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c hc
      exact min_eq_right (hex c hc).le
    rw [heq, le_div_iff₀ hd_pos, one_mul]
    exact_mod_cast hsum

/-- Per-set domination bound for Set-Level Server Fair Reception: for any capped `{2}`-dominating
function `f'` on `G □ H` (viewed via its rows `row g : Row W`) and any nonempty `S ⊆ V(H)`,
$$\gamma(G) \le \sum_{c \in V(G)} \operatorname{cost}(\mathrm{row}(c), S).$$ -/
lemma domNum_le_sum_sfr2Cost (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (o : Row W → Finset W → ℝ) (σ : Row W → Finset W → W → ℝ)
    (ho : ∀ t S, 0 ≤ o t S) (hσ : ∀ t S u, 0 ≤ σ t S u)
    (row : V → Row W)
    (hdom : IsTwoDomFun (G □ H) (fun p => (row p.1 p.2 : ℕ)))
    (S : Finset W) (hS : S.Nonempty)
    (hprob : ∀ t : Row W, S ⊆ D2 H t →
      o t S + ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H t u), σ t S u = 1) :
    (domNum G : ℝ) ≤ ∑ c : V, sfr2Cost H o σ (row c) S := by
  -- A = rows hitting S, R = V \ N_G[A]
  let A : Finset V := Finset.univ.filter (fun g => rowHits (row g) S)
  let R : Finset V := Finset.univ \ closedNbhdSet G A
  -- Every g ∈ R satisfies S ⊆ D2 H (row g)
  have hR_D2 : ∀ g ∈ R, S ⊆ D2 H (row g) := by
    intro g hg h hhS
    have hg_not_closed : g ∉ closedNbhdSet G A := (mem_sdiff.mp hg).2
    have hg_not_A : g ∉ A := fun hA => hg_not_closed (subset_closedNbhdSet G A hA)
    have hgh0 : (row g h : ℕ) = 0 := by
      by_contra hne
      have hpos : 0 < (row g h : ℕ) := Nat.pos_of_ne_zero hne
      exact hg_not_A (mem_filter.mpr ⟨mem_univ g, ⟨h, hhS, hpos⟩⟩)
    have hGnbhd0 : ∑ g' ∈ openNbhd G g, (row g' h : ℕ) = 0 := by
      apply Finset.sum_eq_zero
      intro g' hg'
      have hg'_not_A : g' ∉ A := by
        intro hA
        apply hg_not_closed
        exact mem_closedNbhdSet.mpr ⟨g', hA, mem_closedNbhd.mpr (Or.inr ((G.adj_comm _ _).mp (mem_openNbhd.mp hg')))⟩
      by_contra hne
      exact hg'_not_A (mem_filter.mpr ⟨mem_univ g', ⟨h, hhS, Nat.pos_of_ne_zero hne⟩⟩)
    have h2 := hdom (g, h)
    rw [sum_openNbhd_boxProd G H (fun p => (row p.1 p.2 : ℕ)) g h] at h2
    simp only [hgh0, hGnbhd0, zero_add] at h2
    exact mem_filter.mpr ⟨mem_univ h, hgh0, h2⟩
  -- Split R into T1 (vertices with an R-neighbor) and T2 (isolated in G[R])
  let T1 : Finset V := R.filter (fun g => ∃ g' ∈ R, G.Adj g g')
  let T2 : Finset V := R \ T1
  have hT1_noiso : ∀ g ∈ T1, ∃ g' ∈ T1, G.Adj g g' := by
    intro g hg
    obtain ⟨hgR, g', hg'R, hadj⟩ := mem_filter.mp hg
    exact ⟨g', mem_filter.mpr ⟨hg'R, g, hgR, (G.adj_comm _ _).mp hadj⟩, hadj⟩
  obtain ⟨D1, _, hCov1, hcard1⟩ := ore_domination_subset G T1 hT1_noiso
  obtain ⟨D2s, P, hPsubT2, hCov2, hcard2, hPuniq⟩ := lonely_pairing G T2
  have hPsubR : P ⊆ R := hPsubT2.trans sdiff_subset
  -- A ∪ D1 ∪ D2s ∪ P dominates V(G)
  have hDomAll : IsDomSet G (A ∪ D1 ∪ D2s ∪ P) := by
    intro v _
    rw [mem_closedNbhdSet]
    by_cases hv : v ∈ closedNbhdSet G A
    · obtain ⟨a, ha, hcov⟩ := mem_closedNbhdSet.mp hv
      exact ⟨a, mem_union_left _ (mem_union_left _ (mem_union_left _ ha)), hcov⟩
    · have hvR : v ∈ R := mem_sdiff.mpr ⟨mem_univ v, hv⟩
      by_cases hvT1 : v ∈ T1
      · obtain ⟨d, hd, hcov⟩ := mem_closedNbhdSet.mp (hCov1 hvT1)
        exact ⟨d, mem_union_left _ (mem_union_left _ (mem_union_right _ hd)), hcov⟩
      · have hvT2 : v ∈ T2 := mem_sdiff.mpr ⟨hvR, hvT1⟩
        by_cases hvP : v ∈ P
        · exact ⟨v, mem_union_right _ hvP, self_mem_closedNbhd G v⟩
        · obtain ⟨d, hd, hcov⟩ := mem_closedNbhdSet.mp (hCov2 (mem_sdiff.mpr ⟨hvT2, hvP⟩))
          exact ⟨d, mem_union_left _ (mem_union_right _ hd), hcov⟩
  -- Domination inequality: γ(G) ≤ |A| + (1/2)|R| + (1/2)|P|
  have hgamma_le : (domNum G : ℝ) ≤
      (A.card : ℝ) + (1 / 2 : ℝ) * (R.card : ℝ) + (1 / 2 : ℝ) * (P.card : ℝ) := by
    have h1 : domNum G ≤ (A ∪ D1 ∪ D2s ∪ P).card := domNum_le_card hDomAll
    have h2 : (A ∪ D1 ∪ D2s ∪ P).card ≤ A.card + D1.card + D2s.card + P.card := by
      calc (A ∪ D1 ∪ D2s ∪ P).card
          ≤ (A ∪ D1 ∪ D2s).card + P.card := card_union_le _ _
        _ ≤ (A ∪ D1).card + D2s.card + P.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ A.card + D1.card + D2s.card + P.card := by
            have := card_union_le A D1; omega
    have hT12 : T2.card + T1.card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hnat : 2 * domNum G ≤ 2 * A.card + R.card + P.card := by omega
    have hreal : (2 : ℝ) * (domNum G : ℝ) ≤ 2 * (A.card : ℝ) + (R.card : ℝ) + (P.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- A and R are disjoint
  have hAR_disj : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro g hgA hgR
    exact (mem_sdiff.mp hgR).2 (subset_closedNbhdSet G A hgA)
  -- Every neighbor c of a lonely row p ∈ P lies outside A and outside R
  have hP_nbhd_out : ∀ p ∈ P, ∀ c ∈ openNbhd G p, c ∉ A ∧ c ∉ R := by
    intro p hp c hc
    have hpT2 : p ∈ T2 := hPsubT2 hp
    have hpR : p ∈ R := (mem_sdiff.mp hpT2).1
    have hp_notT1 : p ∉ T1 := (mem_sdiff.mp hpT2).2
    have hadj : G.Adj p c := mem_openNbhd.mp hc
    constructor
    · intro hcA
      exact (mem_sdiff.mp hpR).2
        (mem_closedNbhdSet.mpr ⟨c, hcA, mem_closedNbhd.mpr (Or.inr ((G.adj_comm _ _).mp hadj))⟩)
    · intro hcR
      exact hp_notT1 (mem_filter.mpr ⟨hpR, c, hcR, hadj⟩)
  -- Payment from lonely row p ∈ P to neighbor c
  let pay : V → V → ℝ := fun p c => sfr2ServerCharge H σ (row c) S (row p)
  -- For every p ∈ P, (1/2) o(row p, S) + ∑_{c ∈ N_G(p)} pay p c ≥ 1/2
  have hP_paid : ∀ p ∈ P,
      (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * o (row p) S + ∑ c ∈ openNbhd G p, pay p c := by
    intro p hp
    have hSD2 : S ⊆ D2 H (row p) := hR_D2 p (hPsubR hp)
    have hpr := hprob (row p) hSD2
    -- Swap sums in ∑_{c ∈ N(p)} pay p c
    have hswap : ∑ c ∈ openNbhd G p, pay p c =
        (1 / 2 : ℝ) * ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H (row p) u),
          σ (row p) S u * ∑ c ∈ openNbhd G p,
            min (1 : ℝ) ((row c u : ℝ) / (defRow H (row p) u : ℝ)) := by
      simp only [pay, sfr2ServerCharge, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
    rw [hswap]
    have hsum_ge : ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H (row p) u), σ (row p) S u ≤
        ∑ u ∈ Finset.univ.filter (fun u => 0 < defRow H (row p) u),
          σ (row p) S u * ∑ c ∈ openNbhd G p,
            min (1 : ℝ) ((row c u : ℝ) / (defRow H (row p) u : ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have hdef_pos : 0 < defRow H (row p) u := (mem_filter.mp hu).2
      have hdom_u := hdom (p, u)
      rw [sum_openNbhd_boxProd G H (fun q => (row q.1 q.2 : ℕ)) p u] at hdom_u
      dsimp only at hdom_u
      have hdef_le : defRow H (row p) u ≤ ∑ c ∈ openNbhd G p, (row c u : ℕ) := by
        unfold defRow
        omega
      have h1 := one_le_sum_min_div (openNbhd G p) (fun c => (row c u : ℕ))
        (defRow H (row p) u) hdef_pos hdef_le
      have hσ_nn : 0 ≤ σ (row p) S u := hσ (row p) S u
      nlinarith
    linarith
  -- Total payment charged to each row c ∈ V(G)
  let totalPay : V → ℝ := fun c =>
    if c ∈ A then 1
    else if c ∈ R then (1 / 2 : ℝ) + (if c ∈ P then (1 / 2 : ℝ) * o (row c) S else 0)
    else ∑ p ∈ P.filter (fun p => G.Adj c p), pay p c
  -- Step 1: ∑ c, totalPay c ≥ |A| + (1/2)|R| + (1/2)|P|
  have hsum_totalPay :
      (A.card : ℝ) + (1 / 2 : ℝ) * (R.card : ℝ) + (1 / 2 : ℝ) * (P.card : ℝ) ≤
        ∑ c : V, totalPay c := by
    let O : Finset V := Finset.univ \ (A ∪ R)
    have hpart : (Finset.univ : Finset V) = (A ∪ R) ∪ O := by
      ext c; simp [O]
    have hdisjO : Disjoint (A ∪ R) O := disjoint_sdiff
    have hsplit : ∑ c : V, totalPay c =
        (∑ c ∈ A, totalPay c) + (∑ c ∈ R, totalPay c) + (∑ c ∈ O, totalPay c) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisjO, Finset.sum_union hAR_disj]
    have hA_sum : ∑ c ∈ A, totalPay c = (A.card : ℝ) := by
      have : ∀ c ∈ A, totalPay c = 1 := fun c hc => by simp [totalPay, hc]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hR_sum : ∑ c ∈ R, totalPay c =
        (1 / 2 : ℝ) * (R.card : ℝ) + ∑ p ∈ P, (1 / 2 : ℝ) * o (row p) S := by
      have hEq : ∀ c ∈ R, totalPay c =
          (1 / 2 : ℝ) + (if c ∈ P then (1 / 2 : ℝ) * o (row c) S else 0) := by
        intro c hc
        have hcA : c ∉ A := Finset.disjoint_right.mp hAR_disj hc
        simp [totalPay, hcA, hc]
      rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_comm (R.card : ℝ)]
      congr 1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hPsubR]
    have hO_sum : ∑ c ∈ O, totalPay c = ∑ p ∈ P, ∑ c ∈ openNbhd G p, pay p c := by
      have hEq : ∀ c ∈ O, totalPay c = ∑ p ∈ P, if G.Adj p c then pay p c else 0 := by
        intro c hc
        have hc_not : c ∉ A ∪ R := (mem_sdiff.mp hc).2
        have hcA : c ∉ A := fun h => hc_not (mem_union_left R h)
        have hcR : c ∉ R := fun h => hc_not (mem_union_right A h)
        simp only [totalPay, hcA, hcR, ↓reduceIte, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        simp [G.adj_comm]
      rw [Finset.sum_congr rfl hEq, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext c
      simp only [mem_filter, mem_openNbhd, O, mem_sdiff, mem_univ, mem_union, true_and]
      constructor
      · exact fun ⟨_, hadj⟩ => hadj
      · intro hadj
        have hout := hP_nbhd_out p hp c (mem_openNbhd.mpr hadj)
        exact ⟨not_or.mpr hout, hadj⟩
    rw [hsplit, hA_sum, hR_sum, hO_sum]
    have hP_sum : (1 / 2 : ℝ) * (P.card : ℝ) ≤
        (∑ p ∈ P, (1 / 2 : ℝ) * o (row p) S) + ∑ p ∈ P, ∑ c ∈ openNbhd G p, pay p c := by
      rw [← Finset.sum_add_distrib]
      calc (1 / 2 : ℝ) * (P.card : ℝ)
          = ∑ _p ∈ P, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P, ((1 / 2 : ℝ) * o (row p) S + ∑ c ∈ openNbhd G p, pay p c) :=
            Finset.sum_le_sum hP_paid
    linarith
  -- Step 2: for every c : V, totalPay c ≤ sfr2Cost H o σ (row c) S
  have hpay_le : ∀ c : V, totalPay c ≤ sfr2Cost H o σ (row c) S := by
    intro c
    by_cases hcA : c ∈ A
    · have hhit : rowHits (row c) S := (mem_filter.mp hcA).2
      simp [totalPay, hcA, sfr2Cost, hhit]
    · have hnohit : ¬ rowHits (row c) S := fun h => hcA (mem_filter.mpr ⟨mem_univ c, h⟩)
      by_cases hcR : c ∈ R
      · have hSD2 : S ⊆ D2 H (row c) := hR_D2 c hcR
        simp only [totalPay, hcA, hcR, ↓reduceIte, sfr2Cost, hnohit, hSD2]
        refine le_trans ?_ (le_max_left _ _)
        split_ifs
        · exact le_rfl
        · linarith [ho (row c) S]
      · simp only [totalPay, hcA, hcR, ↓reduceIte, sfr2Cost, hnohit]
        refine le_trans ?_ (le_max_right _ _)
        let Pc := P.filter (fun p => G.Adj c p)
        by_cases hPc : Pc = ∅
        · simp [Pc, hPc, sfr2MaxServer_nonneg]
        · obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hPc
          have hpP : p ∈ P := (mem_filter.mp hp).1
          have hcp : G.Adj c p := (mem_filter.mp hp).2
          have hPc_eq : Pc = {p} := by
            ext q
            simp only [Pc, mem_filter, mem_singleton]
            constructor
            · rintro ⟨hqP, hcq⟩
              exact hPuniq c q hqP p hpP hcq hcp
            · rintro rfl
              exact ⟨hpP, hcp⟩
          rw [show P.filter (fun p => G.Adj c p) = {p} from hPc_eq, Finset.sum_singleton]
          exact sfr2ServerCharge_le_maxServer H σ (row c) S (row p) (hR_D2 p (hPsubR hpP))
  have _ := hS
  calc (domNum G : ℝ)
      ≤ (A.card : ℝ) + (1 / 2 : ℝ) * (R.card : ℝ) + (1 / 2 : ℝ) * (P.card : ℝ) := hgamma_le
    _ ≤ ∑ c : V, totalPay c := hsum_totalPay
    _ ≤ ∑ c : V, sfr2Cost H o σ (row c) S := Finset.sum_le_sum (fun c _ => hpay_le c)

/-- **Theorem 2 (Set-Level Server Fair Reception):**
For all finite simple graphs `G, H` and every feasible `SFR₂` scheme `(μ, o, σ)` on `H`,
$$\mathrm{SFR}_2(\mu) \cdot \gamma(G) \le \gamma_{\{2\}}(G \square H).$$ -/
theorem twoDom_boxProd_ge_sfr2 (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {μ : Finset W → ℝ} {o : Row W → Finset W → ℝ} {σ : Row W → Finset W → W → ℝ}
    (hfeas : IsSFR2Feasible H μ o σ) :
    sfr2Mass μ * (domNum G : ℝ) ≤ (twoDomNum (G □ H) : ℝ) := by
  obtain ⟨f, hf_dom, hf_sum⟩ := exists_min_twoDomFun (G □ H)
  let f' : V × W → ℕ := fun p => min (f p) 2
  have hf'_dom : IsTwoDomFun (G □ H) f' := isTwoDomFun_min_two hf_dom
  let row : V → Row W := fun g h => ⟨f' (g, h), by
    have : f' (g, h) ≤ 2 := Nat.min_le_right _ _
    omega⟩
  have hrow_dom : IsTwoDomFun (G □ H) (fun p => (row p.1 p.2 : ℕ)) := hf'_dom
  have h1 : sfr2Mass μ * (domNum G : ℝ) ≤
      ∑ S : Finset W, μ S * ∑ c : V, sfr2Cost H o σ (row c) S := by
    rw [sfr2Mass, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S _
    by_cases hS : S.Nonempty
    · exact mul_le_mul_of_nonneg_left
        (domNum_le_sum_sfr2Cost G H o σ hfeas.o_nonneg hfeas.σ_nonneg row hrow_dom S hS
          (fun t ht => hfeas.prob t S hS ht))
        (hfeas.μ_nonneg S)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, hfeas.μ_empty]
      simp
  have h2 : ∑ S : Finset W, μ S * ∑ c : V, sfr2Cost H o σ (row c) S =
      ∑ c : V, ∑ S : Finset W, μ S * sfr2Cost H o σ (row c) S := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have h3 : ∑ c : V, ∑ S : Finset W, μ S * sfr2Cost H o σ (row c) S ≤
      ∑ c : V, (rowWeight (row c) : ℝ) :=
    Finset.sum_le_sum (fun c _ => hfeas.row_cond (row c))
  have h4 : ∑ c : V, (rowWeight (row c) : ℝ) ≤ (twoDomNum (G □ H) : ℝ) := by
    rw [← hf_sum]
    have hnat : ∑ c : V, rowWeight (row c) ≤ ∑ p : V × W, f p := by
      simp only [rowWeight, row]
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_le_sum (fun p _ => Nat.min_le_left _ _)
    exact_mod_cast hnat
  linarith

end BHK2
