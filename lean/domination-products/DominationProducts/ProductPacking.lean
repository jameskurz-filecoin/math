module

public import DominationProducts.Defs

/-!
# Three-Line Product Packing Theorems: Italian Domination and `{2}`-Domination

Formalizes the three-line fractional product packing bounds over Mathlib's
`SimpleGraph.boxProd`:
1. **Italian Domination Product Packing (`italian_product_packing_frac`,
   `italianDomNum_boxProd_ge_packing`):**
   $$\gamma_I(G \square H) \ge \gamma_{I,f}(G \square H) \ge \frac{2\,z_G(V)\,z_H(W)}{\tau_G + \tau_H}$$
   for any finite graphs `G, H` and any fractional packings `z_G, z_H` bounded by `τ_G, τ_H`.
2. **`{2}`-Domination Product Packing (`twoDomNum_boxProd_ge_packing`):**
   $$\gamma_{\{2\}}(G \square H) \ge \frac{2\,z_G(V)\,z_H(W)}{\tau_G + \tau_H - \tau_G\tau_H}.$$
3. **Uniform-packing corollary (`italianDomNum_boxProd_uniform`):**
   $(\Delta_G + \Delta_H + 2)\,\gamma_I(G \square H) \ge 2\,|V(G)|\,|V(H)|$.
-/

@[expose] public section

namespace DominationProducts

open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Three-Line Italian Domination Product Packing (fractional form):**
For any fractional Italian dominating function `f` on `G □ H` and any fractional packings
`zG, zH` with `zG u ≤ τG` and `zH v ≤ τH`,
$$2\,z_G(V)\,z_H(W) \le (\tau_G + \tau_H) \sum_{x \in V \times W} f(x).$$ -/
theorem italian_product_packing_frac (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {f : V × W → ℚ} (hf : IsFracItalianDom (G □ H) f)
    {zG : V → ℚ} (hzG : IsFracPacking G zG) {τG : ℚ} (hτG : ∀ u, zG u ≤ τG)
    {zH : W → ℚ} (hzH : IsFracPacking H zH) {τH : ℚ} (hτH : ∀ v, zH v ≤ τH) :
    2 * (∑ u : V, zG u) * (∑ v : W, zH v) ≤ (τG + τH) * ∑ x : V × W, f x := by
  have h1 : 2 * (∑ u : V, zG u) * (∑ v : W, zH v) ≤
      ∑ u : V, ∑ v : W, zG u * zH v * (2 * f (u, v) + ∑ x ∈ openNbhd (G □ H) (u, v), f x) := by
    calc 2 * (∑ u : V, zG u) * (∑ v : W, zH v)
        = (∑ u : V, 2 * zG u) * (∑ v : W, zH v) := by congr 1; exact Finset.mul_sum _ _ _
      _ = ∑ u : V, (2 * zG u) * (∑ v : W, zH v) := Finset.sum_mul _ _ _
      _ = ∑ u : V, ∑ v : W, zG u * zH v * 2 := by
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _
            ring
      _ ≤ ∑ u : V, ∑ v : W, zG u * zH v * (2 * f (u, v) + ∑ x ∈ openNbhd (G □ H) (u, v), f x) := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          exact mul_le_mul_of_nonneg_left (hf.2 (u, v)) (mul_nonneg (hzG.1 u) (hzH.1 v))
  have h2 : (∑ u : V, ∑ v : W, zG u * zH v * (2 * f (u, v) + ∑ x ∈ openNbhd (G □ H) (u, v), f x)) =
      ∑ u : V, ∑ v : W, f (u, v) *
        (zG u * (∑ v' ∈ closedNbhd H v, zH v') + (∑ u' ∈ closedNbhd G u, zG u') * zH v) := by
    have hsplit : ∀ u : V, ∀ v : W,
        zG u * zH v * (2 * f (u, v) + ∑ x ∈ openNbhd (G □ H) (u, v), f x) =
        (zG u * zH v * f (u, v) + ∑ v' ∈ openNbhd H v, zG u * zH v * f (u, v')) +
        (zG u * zH v * f (u, v) + ∑ u' ∈ openNbhd G u, zG u * zH v * f (u', v)) := by
      intro u v
      rw [sum_openNbhd_boxProd, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      ring
    simp_rw [hsplit]
    have hadd2 : ∀ u : V,
        (∑ v : W, ((zG u * zH v * f (u, v) + ∑ v' ∈ openNbhd H v, zG u * zH v * f (u, v')) +
          (zG u * zH v * f (u, v) + ∑ u' ∈ openNbhd G u, zG u * zH v * f (u', v)))) =
        (∑ v : W, (zG u * zH v * f (u, v) + ∑ v' ∈ openNbhd H v, zG u * zH v * f (u, v'))) +
        (∑ v : W, (zG u * zH v * f (u, v) + ∑ u' ∈ openNbhd G u, zG u * zH v * f (u', v))) :=
      fun u => Finset.sum_add_distrib
    rw [Finset.sum_congr rfl (fun u _ => hadd2 u), Finset.sum_add_distrib]
    have hH_swap : ∀ u : V,
        (∑ v : W, (zG u * zH v * f (u, v) + ∑ v' ∈ openNbhd H v, zG u * zH v * f (u, v'))) =
        ∑ v : W, f (u, v) * (zG u * ∑ v' ∈ closedNbhd H v, zH v') := by
      intro u
      rw [Finset.sum_add_distrib, sum_openNbhd_swap H (fun v v' => zG u * zH v * f (u, v'))]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [closedNbhd_eq_insert_openNbhd, Finset.sum_insert (not_mem_openNbhd_self H v),
        mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro v' _; ring
    have hG_swap :
        (∑ u : V, ∑ v : W, (zG u * zH v * f (u, v) + ∑ u' ∈ openNbhd G u, zG u * zH v * f (u', v))) =
        ∑ u : V, ∑ v : W, f (u, v) * ((∑ u' ∈ closedNbhd G u, zG u') * zH v) := by
      rw [Finset.sum_comm]
      have hinner : ∀ v : W,
          (∑ u : V, (zG u * zH v * f (u, v) + ∑ u' ∈ openNbhd G u, zG u * zH v * f (u', v))) =
          ∑ u : V, f (u, v) * ((∑ u' ∈ closedNbhd G u, zG u') * zH v) := by
        intro v
        rw [Finset.sum_add_distrib, sum_openNbhd_swap G (fun u u' => zG u * zH v * f (u', v))]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        rw [closedNbhd_eq_insert_openNbhd, Finset.sum_insert (not_mem_openNbhd_self G u),
          add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl; intro u' _; ring
      simp_rw [hinner]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl (fun u _ => hH_swap u), hG_swap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    ring
  have h3 : (∑ u : V, ∑ v : W, f (u, v) *
        (zG u * (∑ v' ∈ closedNbhd H v, zH v') + (∑ u' ∈ closedNbhd G u, zG u') * zH v)) ≤
      (τG + τH) * ∑ x : V × W, f x := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v _
    have hcoeff : zG u * (∑ v' ∈ closedNbhd H v, zH v') + (∑ u' ∈ closedNbhd G u, zG u') * zH v ≤
        τG + τH := by
      have ha : zG u * (∑ v' ∈ closedNbhd H v, zH v') ≤ τG * 1 :=
        mul_le_mul (hτG u) (hzH.2 v) (Finset.sum_nonneg fun v' _ => hzH.1 v')
          (le_trans (hzG.1 u) (hτG u))
      have hb : (∑ u' ∈ closedNbhd G u, zG u') * zH v ≤ 1 * τH :=
        mul_le_mul (hzG.2 u) (hτH v) (hzH.1 v) (by norm_num)
      linarith
    rw [mul_comm (τG + τH)]
    exact mul_le_mul_of_nonneg_left hcoeff (hf.1 (u, v))
  exact h1.trans (h2 ▸ h3)

/-- **Three-Line Italian Domination Product Packing Theorem (`γ_I`):**
For all finite graphs `G, H` and fractional packings `zG ≤ τG`, `zH ≤ τH`,
$$2\,z_G(V)\,z_H(W) \le (\tau_G + \tau_H)\,\gamma_I(G \square H).$$ -/
theorem italianDomNum_boxProd_ge_packing (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {zG : V → ℚ} (hzG : IsFracPacking G zG) {τG : ℚ} (hτG : ∀ u, zG u ≤ τG)
    {zH : W → ℚ} (hzH : IsFracPacking H zH) {τH : ℚ} (hτH : ∀ v, zH v ≤ τH) :
    2 * (∑ u : V, zG u) * (∑ v : W, zH v) ≤ (τG + τH) * (italianDomNum (G □ H) : ℚ) := by
  obtain ⟨f, hf, hsum⟩ := exists_min_italianDomFun (G □ H)
  rw [← hsum, Nat.cast_sum]
  exact italian_product_packing_frac G H (isItalianDomFun_to_frac hf) hzG hτG hzH hτH

/-- **Uniform-packing corollary for Italian domination:**
If $\Delta_G \ge d_G(u)$ for all $u$ and $\Delta_H \ge d_H(v)$ for all $v$, then
$$2\,|V|\,|W| \le (\Delta_G + \Delta_H + 2)\,\gamma_I(G \square H).$$ -/
theorem italianDomNum_boxProd_uniform (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (ΔG ΔH : ℕ) (hΔG : ∀ u, (openNbhd G u).card ≤ ΔG) (hΔH : ∀ v, (openNbhd H v).card ≤ ΔH) :
    2 * Fintype.card V * Fintype.card W ≤ (ΔG + ΔH + 2) * italianDomNum (G □ H) := by
  let τG : ℚ := 1 / ((ΔG + 1 : ℕ) : ℚ)
  let τH : ℚ := 1 / ((ΔH + 1 : ℕ) : ℚ)
  have hτG_pos : (0 : ℚ) < ((ΔG + 1 : ℕ) : ℚ) := by positivity
  have hτH_pos : (0 : ℚ) < ((ΔH + 1 : ℕ) : ℚ) := by positivity
  have hzG : IsFracPacking G (fun _ => τG) := by
    refine ⟨fun _ => by positivity, fun u => ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, card_closedNbhd]
    dsimp only [τG]
    rw [mul_one_div, div_le_one hτG_pos]
    exact_mod_cast Nat.add_le_add_right (hΔG u) 1
  have hzH : IsFracPacking H (fun _ => τH) := by
    refine ⟨fun _ => by positivity, fun v => ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, card_closedNbhd]
    dsimp only [τH]
    rw [mul_one_div, div_le_one hτH_pos]
    exact_mod_cast Nat.add_le_add_right (hΔH v) 1
  have hpack := italianDomNum_boxProd_ge_packing G H hzG (fun _ => le_rfl) hzH (fun _ => le_rfl)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hpack
  have hmul := mul_le_mul_of_nonneg_left hpack (mul_pos hτG_pos hτH_pos).le
  have hlhs : ((ΔG + 1 : ℕ) : ℚ) * ((ΔH + 1 : ℕ) : ℚ) *
      (2 * ((Fintype.card V : ℚ) * τG) * ((Fintype.card W : ℚ) * τH)) =
      2 * (Fintype.card V : ℚ) * (Fintype.card W : ℚ) := by
    dsimp only [τG, τH]; field_simp
  have hrhs : ((ΔG + 1 : ℕ) : ℚ) * ((ΔH + 1 : ℕ) : ℚ) *
      ((τG + τH) * (italianDomNum (G □ H) : ℚ)) =
      (((ΔG + ΔH + 2 : ℕ) : ℚ)) * (italianDomNum (G □ H) : ℚ) := by
    dsimp only [τG, τH]; push_cast; field_simp; ring
  rw [hlhs, hrhs] at hmul
  exact_mod_cast hmul

/-- **Three-Line `{2}`-Domination Product Packing Theorem (`γ_{2}`):**
For all finite graphs `G, H` and fractional packings `zG ≤ τG`, `zH ≤ τH` with `τG, τH ≤ 1`,
$$2\,z_G(V)\,z_H(W) \le (\tau_G + \tau_H - \tau_G\tau_H)\,\gamma_{\{2\}}(G \square H).$$ -/
theorem twoDomNum_boxProd_ge_packing (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    {zG : V → ℚ} (hzG : IsFracPacking G zG) {τG : ℚ} (hτG : ∀ u, zG u ≤ τG) (hτG1 : τG ≤ 1)
    {zH : W → ℚ} (hzH : IsFracPacking H zH) {τH : ℚ} (hτH : ∀ v, zH v ≤ τH) (hτH1 : τH ≤ 1) :
    2 * (∑ u : V, zG u) * (∑ v : W, zH v) ≤ (τG + τH - τG * τH) * (twoDomNum (G □ H) : ℚ) := by
  obtain ⟨f, hf, hsum⟩ := exists_min_twoDomFun (G □ H)
  rw [← hsum, Nat.cast_sum]
  have h1 : 2 * (∑ u : V, zG u) * (∑ v : W, zH v) ≤
      ∑ u : V, ∑ v : W, zG u * zH v * ((f (u, v) : ℚ) + ∑ x ∈ openNbhd (G □ H) (u, v), (f x : ℚ)) := by
    calc 2 * (∑ u : V, zG u) * (∑ v : W, zH v)
        = (∑ u : V, 2 * zG u) * (∑ v : W, zH v) := by congr 1; exact Finset.mul_sum _ _ _
      _ = ∑ u : V, (2 * zG u) * (∑ v : W, zH v) := Finset.sum_mul _ _ _
      _ = ∑ u : V, ∑ v : W, zG u * zH v * 2 := by
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _
            ring
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          have hf2 : (2 : ℚ) ≤ (f (u, v) : ℚ) + ∑ x ∈ openNbhd (G □ H) (u, v), (f x : ℚ) := by
            exact_mod_cast hf (u, v)
          exact mul_le_mul_of_nonneg_left hf2 (mul_nonneg (hzG.1 u) (hzH.1 v))
  have h2 : (∑ u : V, ∑ v : W, zG u * zH v * ((f (u, v) : ℚ) + ∑ x ∈ openNbhd (G □ H) (u, v), (f x : ℚ))) =
      ∑ u : V, ∑ v : W, (f (u, v) : ℚ) *
        (zG u * (∑ v' ∈ closedNbhd H v, zH v') + (∑ u' ∈ closedNbhd G u, zG u') * zH v - zG u * zH v) := by
    have hsplit : ∀ u : V, ∀ v : W,
        zG u * zH v * ((f (u, v) : ℚ) + ∑ x ∈ openNbhd (G □ H) (u, v), (f x : ℚ)) =
        (zG u * zH v * (f (u, v) : ℚ) + ∑ v' ∈ openNbhd H v, zG u * zH v * (f (u, v') : ℚ)) +
        (∑ u' ∈ openNbhd G u, zG u * zH v * (f (u', v) : ℚ)) := by
      intro u v
      rw [sum_openNbhd_boxProd, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      ring
    simp_rw [hsplit]
    have hadd2 : ∀ u : V,
        (∑ v : W, ((zG u * zH v * (f (u, v) : ℚ) + ∑ v' ∈ openNbhd H v, zG u * zH v * (f (u, v') : ℚ)) +
          ∑ u' ∈ openNbhd G u, zG u * zH v * (f (u', v) : ℚ))) =
        (∑ v : W, (zG u * zH v * (f (u, v) : ℚ) + ∑ v' ∈ openNbhd H v, zG u * zH v * (f (u, v') : ℚ))) +
        (∑ v : W, ∑ u' ∈ openNbhd G u, zG u * zH v * (f (u', v) : ℚ)) :=
      fun u => Finset.sum_add_distrib
    rw [Finset.sum_congr rfl (fun u _ => hadd2 u), Finset.sum_add_distrib]
    have hH_swap : ∀ u : V,
        (∑ v : W, (zG u * zH v * (f (u, v) : ℚ) + ∑ v' ∈ openNbhd H v, zG u * zH v * (f (u, v') : ℚ))) =
        ∑ v : W, (f (u, v) : ℚ) * (zG u * ∑ v' ∈ closedNbhd H v, zH v') := by
      intro u
      rw [Finset.sum_add_distrib, sum_openNbhd_swap H (fun v v' => zG u * zH v * (f (u, v') : ℚ)),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      rw [closedNbhd_eq_insert_openNbhd, Finset.sum_insert (not_mem_openNbhd_self H v),
        mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro v' _; ring
    have hG_swap :
        (∑ u : V, ∑ v : W, ∑ u' ∈ openNbhd G u, zG u * zH v * (f (u', v) : ℚ)) =
        ∑ u : V, ∑ v : W, (f (u, v) : ℚ) * ((∑ u' ∈ openNbhd G u, zG u') * zH v) := by
      rw [Finset.sum_comm]
      have hinner : ∀ v : W,
          (∑ u : V, ∑ u' ∈ openNbhd G u, zG u * zH v * (f (u', v) : ℚ)) =
          ∑ u : V, (f (u, v) : ℚ) * ((∑ u' ∈ openNbhd G u, zG u') * zH v) := by
        intro v
        rw [sum_openNbhd_swap G (fun u u' => zG u * zH v * (f (u', v) : ℚ))]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u' _; ring
      simp_rw [hinner]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl (fun u _ => hH_swap u), hG_swap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    rw [closedNbhd_eq_insert_openNbhd G u, Finset.sum_insert (not_mem_openNbhd_self G u)]
    ring
  have h3 : (∑ u : V, ∑ v : W, (f (u, v) : ℚ) *
        (zG u * (∑ v' ∈ closedNbhd H v, zH v') + (∑ u' ∈ closedNbhd G u, zG u') * zH v - zG u * zH v)) ≤
      (τG + τH - τG * τH) * ∑ x : V × W, (f x : ℚ) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v _
    have hcoeff : zG u * (∑ v' ∈ closedNbhd H v, zH v') + (∑ u' ∈ closedNbhd G u, zG u') * zH v - zG u * zH v ≤
        τG + τH - τG * τH := by
      have ha := hzG.1 u; have hb := hzH.1 v
      have hc := hτG u; have hd := hτH v
      have hNG := hzG.2 u; have hNH := hzH.2 v
      have hstep1 : zG u * (∑ v' ∈ closedNbhd H v, zH v') + (∑ u' ∈ closedNbhd G u, zG u') * zH v - zG u * zH v ≤
          zG u * 1 + 1 * zH v - zG u * zH v := by
        nlinarith
      have hstep2 : zG u + zH v - zG u * zH v ≤ τG + τH - τG * τH := by
        have : (1 - τG) * (1 - τH) ≤ (1 - zG u) * (1 - zH v) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        linarith
      linarith
    rw [mul_comm (τG + τH - τG * τH)]
    exact mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
  exact h1.trans (h2 ▸ h3)

end DominationProducts
