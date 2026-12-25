module

public import BHK2.Theta
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Direct Corollaries of the Server-Client Theorem (`θ(H)`)

Proves:
1. Uniform maximum-degree lower bounds:
   - For $\Delta \ge 2$ and $\Delta(H) \le \Delta$: $\frac{2|V(H)|}{\Delta + 1}\gamma(G) \le \gamma_{\{2\}}(G \square H)$.
   - For $\Delta \le 2$ and $\Delta(H) \le \Delta$: $\frac{4|V(H)|}{\Delta + 4}\gamma(G) \le \gamma_{\{2\}}(G \square H)$.
   - For $d$-regular $H$ ($d \ge 2$): $\frac{2|V(H)|}{d + 1}\gamma(G) \le \gamma_{\{2\}}(G \square H)$.
2. Unconditional exact BHK $k = 2$ for all cubic graphs (and all $1 \le \delta(H)$, $\Delta(H) \le 3$):
   $\gamma(G)\gamma(H) \le \gamma_{\{2\}}(G \square H)$.
3. Unconditional exact BHK $k = 2$ for all 1-subdivisions $S(G_0)$ of arbitrary finite simple graphs $G_0$.
-/

@[expose] public section

namespace BHK2

open Finset

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-! ### Uniform Degree Bounds -/

/-- Uniform maximum-degree bound: if $\Delta(H) \le \Delta$ and $2 \le \Delta$, then
$$\frac{2 |V(H)|}{\Delta + 1} \gamma(G) \le \gamma_{\{2\}}(G \square H).$$ -/
theorem twoDom_boxProd_ge_of_maxDeg_ge_two (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : ∀ u : W, (openNbhd H u).card ≤ Δ) :
    (2 * (Fintype.card W : ℝ) / ((Δ : ℝ) + 1)) * (domNum G : ℝ) ≤
      (twoDomNum (G □ H) : ℝ) := by
  let c : ℝ := 2 / ((Δ : ℝ) + 1)
  have hden : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hfeas : IsThetaFeasible H Finset.univ (fun _ => c) := {
    nonneg := fun _ => by positivity
    supp := fun u hu => (hu (mem_univ u)).elim
    condA := fun u => by
      have hcard : ((openNbhd H u).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg u
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc_nn : 0 ≤ c := by positivity
      have hstep : c + (1 / 4 : ℝ) * ((openNbhd H u).card * c) ≤ c + (1 / 4 : ℝ) * ((Δ : ℝ) * c) := by
        nlinarith
      have hcalc : c + (1 / 4 : ℝ) * ((Δ : ℝ) * c) ≤ 1 := by
        dsimp only [c]
        rw [show (2 / ((Δ : ℝ) + 1)) + (1 / 4 : ℝ) * ((Δ : ℝ) * (2 / ((Δ : ℝ) + 1))) =
            (4 + (Δ : ℝ)) / (2 * ((Δ : ℝ) + 1)) by field_simp; ring]
        rw [div_le_one (by positivity)]
        linarith
      linarith
    condB := fun u => by
      have hcard : ((openNbhd H u).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg u
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc_nn : 0 ≤ c := by positivity
      have hstep : c + (openNbhd H u).card * c ≤ c + (Δ : ℝ) * c := by nlinarith
      have hcalc : c + (Δ : ℝ) * c = 2 := by
        dsimp only [c]
        field_simp
        ring
      linarith
  }
  have h := twoDom_boxProd_ge_theta_univ G H hfeas
  have hsum : (∑ _v : W, c) = 2 * (Fintype.card W : ℝ) / ((Δ : ℝ) + 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [c]
    ring
  rwa [hsum] at h

/-- Uniform lower bound for $\Delta(H) \le \Delta \le 2$:
$$\frac{4 |V(H)|}{\Delta + 4} \gamma(G) \le \gamma_{\{2\}}(G \square H).$$ -/
theorem twoDom_boxProd_ge_of_maxDeg_le_two (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {Δ : ℕ} (hΔ : Δ ≤ 2) (hdeg : ∀ u : W, (openNbhd H u).card ≤ Δ) :
    (4 * (Fintype.card W : ℝ) / ((Δ : ℝ) + 4)) * (domNum G : ℝ) ≤
      (twoDomNum (G □ H) : ℝ) := by
  let c : ℝ := 4 / ((Δ : ℝ) + 4)
  have hden : (0 : ℝ) < (Δ : ℝ) + 4 := by positivity
  have hΔR : (Δ : ℝ) ≤ 2 := by exact_mod_cast hΔ
  have hfeas : IsThetaFeasible H Finset.univ (fun _ => c) := {
    nonneg := fun _ => by positivity
    supp := fun u hu => (hu (mem_univ u)).elim
    condA := fun u => by
      have hcard : ((openNbhd H u).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg u
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc_nn : 0 ≤ c := by positivity
      have hstep : c + (1 / 4 : ℝ) * ((openNbhd H u).card * c) ≤ c + (1 / 4 : ℝ) * ((Δ : ℝ) * c) := by
        nlinarith
      have hcalc : c + (1 / 4 : ℝ) * ((Δ : ℝ) * c) = 1 := by
        dsimp only [c]
        field_simp
        ring
      linarith
    condB := fun u => by
      have hcard : ((openNbhd H u).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg u
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc_nn : 0 ≤ c := by positivity
      have hstep : c + (openNbhd H u).card * c ≤ c + (Δ : ℝ) * c := by nlinarith
      have hcalc : c + (Δ : ℝ) * c ≤ 2 := by
        dsimp only [c]
        rw [show (4 / ((Δ : ℝ) + 4)) + (Δ : ℝ) * (4 / ((Δ : ℝ) + 4)) =
            (4 * ((Δ : ℝ) + 1)) / ((Δ : ℝ) + 4) by field_simp; ring]
        rw [div_le_iff₀ hden]
        linarith
      linarith
  }
  have h := twoDom_boxProd_ge_theta_univ G H hfeas
  have hsum : (∑ _v : W, c) = 4 * (Fintype.card W : ℝ) / ((Δ : ℝ) + 4) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [c]
    ring
  rwa [hsum] at h

/-- Regular-graph specialization: for any $d$-regular $H$ with $d \ge 2$,
$$\frac{2|V(H)|}{d + 1}\gamma(G) \le \gamma_{\{2\}}(G \square H).$$ -/
theorem twoDom_boxProd_ge_of_regular (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {d : ℕ} (hd : 2 ≤ d) (hreg : ∀ u : W, (openNbhd H u).card = d) :
    (2 * (Fintype.card W : ℝ) / ((d : ℝ) + 1)) * (domNum G : ℝ) ≤
      (twoDomNum (G □ H) : ℝ) :=
  twoDom_boxProd_ge_of_maxDeg_ge_two G H hd (fun u => (hreg u).le)

/-! ### Exact BHK `k = 2` for All Cubic Graphs (and All `δ ≥ 1, Δ ≤ 3`) -/

/-- Unconditional exact BHK `k = 2` whenever $\delta(H) \ge 1$ and $\Delta(H) \le 3$:
$$\gamma(G)\gamma(H) \le \gamma_{\{2\}}(G \square H).$$ -/
theorem bhk2_of_minDeg_ge_one_maxDeg_le_three (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hmin : ∀ u : W, ∃ v : W, H.Adj u v)
    (hmax : ∀ u : W, (openNbhd H u).card ≤ 3) :
    domNum G * domNum H ≤ twoDomNum (G □ H) := by
  have hore : (2 : ℝ) * (domNum H : ℝ) ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast ore_domNum_le H hmin
  have htheta := twoDom_boxProd_ge_of_maxDeg_ge_two G H (Δ := 3) (by decide) hmax
  have hreal : (domNum G : ℝ) * (domNum H : ℝ) ≤ (twoDomNum (G □ H) : ℝ) := by
    have hcoeff : (2 * (Fintype.card W : ℝ) / ((3 : ℕ) + 1 : ℝ)) = (Fintype.card W : ℝ) / 2 := by
      norm_num
      ring
    rw [hcoeff] at htheta
    have hg_nn : (0 : ℝ) ≤ (domNum G : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hreal

/-- **Unconditional exact BHK `k = 2` for ALL cubic (3-regular) graphs `H`:**
$$\gamma(G)\gamma(H) \le \gamma_{\{2\}}(G \square H).$$ -/
theorem bhk2_of_cubic (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (hcubic : ∀ u : W, (openNbhd H u).card = 3) :
    domNum G * domNum H ≤ twoDomNum (G □ H) := by
  refine bhk2_of_minDeg_ge_one_maxDeg_le_three G H ?_ (fun u => (hcubic u).le)
  intro u
  have hpos : 0 < (openNbhd H u).card := by rw [hcubic u]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, mem_openNbhd.mp hv⟩

/-! ### Exact BHK `k = 2` for All 1-Subdivisions `S(G₀)` -/

/-- Vertex set of the 1-subdivision $S(G_0)$: original vertices `U` plus subdivision vertices
for every edge of `G₀`. -/
abbrev SubdivVert (G₀ : SimpleGraph U) [DecidableRel G₀.Adj] :=
  U ⊕ { e : Sym2 U // e ∈ G₀.edgeFinset }

/-- The 1-subdivision $S(G_0)$ of a finite simple graph $G_0$:
each edge `e = {a, b}` is replaced by a path `a - e - b`. -/
def subdivision (G₀ : SimpleGraph U) [DecidableRel G₀.Adj] : SimpleGraph (SubdivVert G₀) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inr e => u ∈ e.val
    | Sum.inr e, Sum.inl u => u ∈ e.val
    | _, _ => False
  symm := ⟨fun x y => by cases x <;> cases y <;> simp⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

instance (G₀ : SimpleGraph U) [DecidableRel G₀.Adj] : DecidableRel (subdivision G₀).Adj :=
  fun x y => match x, y with
    | Sum.inl u, Sum.inr e => inferInstanceAs (Decidable (u ∈ e.val))
    | Sum.inr e, Sum.inl u => inferInstanceAs (Decidable (u ∈ e.val))
    | Sum.inl _, Sum.inl _ => Decidable.isFalse id
    | Sum.inr _, Sum.inr _ => Decidable.isFalse id

/-- Every subdivision vertex `inr e` has at most `2` neighbors in `S(G₀)`. -/
lemma subdivision_edge_card_le_two (G₀ : SimpleGraph U) [DecidableRel G₀.Adj]
    (e : { e : Sym2 U // e ∈ G₀.edgeFinset }) :
    (openNbhd (subdivision G₀) (Sum.inr e)).card ≤ 2 := by
  rcases e with ⟨e, he⟩
  refine Sym2.ind (fun a b => ?_) e he
  intro hab
  have hsub : openNbhd (subdivision G₀) (Sum.inr ⟨s(a, b), hab⟩) ⊆
      ({Sum.inl a, Sum.inl b} : Finset (SubdivVert G₀)) := by
    intro x hx
    rw [mem_openNbhd] at hx
    cases x with
    | inl u =>
      simp only [subdivision, Sym2.mem_iff] at hx
      simp only [mem_insert, mem_singleton, Sum.inl.injEq]
      exact hx
    | inr e' =>
      simp [subdivision] at hx
  calc (openNbhd (subdivision G₀) (Sum.inr ⟨s(a, b), hab⟩)).card
      ≤ ({Sum.inl a, Sum.inl b} : Finset (SubdivVert G₀)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- **Unconditional exact BHK `k = 2` for ALL 1-subdivisions `S(G₀)`:**
for every finite simple graph $G_0$ and every finite simple graph $G$,
$$\gamma(G)\gamma(S(G_0)) \le \gamma_{\{2\}}(G \square S(G_0)).$$ -/
theorem bhk2_of_subdivision (G : SimpleGraph V) (G₀ : SimpleGraph U)
    [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    [DecidableRel (G □ subdivision G₀).Adj] :
    domNum G * domNum (subdivision G₀) ≤ twoDomNum (G □ subdivision G₀) := by
  -- Put y = 1 on original vertices U and y = 0 on subdivision vertices
  let y : SubdivVert G₀ → ℝ := fun x => match x with
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  have hfeas : IsThetaFeasible (subdivision G₀) Finset.univ y := {
    nonneg := fun x => by cases x <;> norm_num [y]
    supp := fun x hx => (hx (mem_univ x)).elim
    condA := fun x => by
      cases x with
      | inl u =>
        have hsum0 : ∑ v ∈ openNbhd (subdivision G₀) (Sum.inl u), y v = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          rw [mem_openNbhd] at hv
          cases v with
          | inl _ => simp [subdivision] at hv
          | inr _ => rfl
        simp [y, hsum0]
      | inr e =>
        have hsum_le : ∑ v ∈ openNbhd (subdivision G₀) (Sum.inr e), y v ≤ 2 := by
          calc ∑ v ∈ openNbhd (subdivision G₀) (Sum.inr e), y v
              ≤ ∑ _v ∈ openNbhd (subdivision G₀) (Sum.inr e), (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro v _; cases v <;> norm_num [y]
            _ = ((openNbhd (subdivision G₀) (Sum.inr e)).card : ℝ) := by simp
            _ ≤ 2 := by exact_mod_cast subdivision_edge_card_le_two G₀ e
        dsimp only [y]
        linarith
    condB := fun x => by
      cases x with
      | inl u =>
        have hsum0 : ∑ v ∈ openNbhd (subdivision G₀) (Sum.inl u), y v = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          rw [mem_openNbhd] at hv
          cases v with
          | inl _ => simp [subdivision] at hv
          | inr _ => rfl
        simp [y, hsum0]
      | inr e =>
        have hsum_le : ∑ v ∈ openNbhd (subdivision G₀) (Sum.inr e), y v ≤ 2 := by
          calc ∑ v ∈ openNbhd (subdivision G₀) (Sum.inr e), y v
              ≤ ∑ _v ∈ openNbhd (subdivision G₀) (Sum.inr e), (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro v _; cases v <;> norm_num [y]
            _ = ((openNbhd (subdivision G₀) (Sum.inr e)).card : ℝ) := by simp
            _ ≤ 2 := by exact_mod_cast subdivision_edge_card_le_two G₀ e
        dsimp only [y]
        linarith
  }
  have htheta := twoDom_boxProd_ge_theta_univ G (subdivision G₀) hfeas
  have hsum_y : ∑ x : SubdivVert G₀, y x = (Fintype.card U : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp [y]
  rw [hsum_y] at htheta
  -- Original vertices U dominate S(G₀), so domNum (subdivision G₀) ≤ |U|
  have hdomU : IsDomSet (subdivision G₀) (Finset.univ.image Sum.inl) := by
    intro x _
    rw [mem_closedNbhdSet]
    cases x with
    | inl u =>
      exact ⟨Sum.inl u, Finset.mem_image_of_mem _ (mem_univ u), self_mem_closedNbhd _ _⟩
    | inr e =>
      rcases e with ⟨e, he⟩
      refine Sym2.ind (fun a b => ?_) e he
      intro hab
      refine ⟨Sum.inl a, Finset.mem_image_of_mem _ (mem_univ a), ?_⟩
      rw [mem_closedNbhd]
      exact Or.inr (by simp [subdivision])
  have hgamma_le : domNum (subdivision G₀) ≤ Fintype.card U := by
    calc domNum (subdivision G₀)
        ≤ (Finset.univ.image (Sum.inl : U → SubdivVert G₀)).card := domNum_le_card hdomU
      _ ≤ (Finset.univ : Finset U).card := Finset.card_image_le
      _ = Fintype.card U := Finset.card_univ
  have hreal : (domNum G : ℝ) * (domNum (subdivision G₀) : ℝ) ≤
      (twoDomNum (G □ subdivision G₀) : ℝ) := by
    have h1 : (domNum (subdivision G₀) : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hgamma_le
    have hg_nn : (0 : ℝ) ≤ (domNum G : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hreal

end BHK2
