module

public import BHK2.Corollaries

/-!
# Exact Refutation of $\gamma_{\{2\}}(G \square C_4) \ge \gamma(G)\gamma_{\{2\}}(C_4)$ and Sharp $8/3$ Bound

Formalizes:
1. `cycle4` ($C_4$) and exact proof that $\gamma_{\{2\}}(C_4) = 3$.
2. Sharp universal lower bound: $8\gamma(G) \le 3\gamma_{\{2\}}(G \square C_4)$ for all finite simple graphs $G$.
3. Parameterized counterexample family `gadgetC4 m` ($N = 2m \ge 4$, $|V(G_N)| = 4m + \binom{2m}{2}^2$):
   - $\gamma_{\{2\}}(G_N \square C_4) \le 8m$
   - $3m - 1 \le \gamma(G_N)$
4. Exact refutation of the stronger inequality $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma_{\{2\}}(H)$:
   for every $m \ge 4$ (in particular $m = 4$, $|V(G_8)| = 800$, $\gamma_{\{2\}}(G_8 \square C_4) \le 32 < 33 \le \gamma(G_8)\gamma_{\{2\}}(C_4)$),
   $$\gamma_{\{2\}}(G_{2m} \square C_4) < \gamma(G_{2m}) \cdot \gamma_{\{2\}}(C_4).$$
-/

@[expose] public section

namespace BHK2

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The 4-Cycle $C_4$ -/

/-- The 4-cycle graph $C_4$ on `Fin 4` with edges `0-1-2-3-0`. -/
def cycle4 : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

instance : DecidableRel cycle4.Adj :=
  fun i j => inferInstanceAs (Decidable ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))

lemma cycle4_deg (u : Fin 4) : (openNbhd cycle4 u).card = 2 := by
  fin_cases u <;> decide

/-- Exact value $\gamma_{\{2\}}(C_4) = 3$. -/
theorem twoDomNum_cycle4 : twoDomNum cycle4 = 3 := by
  apply le_antisymm
  · -- Upper bound: f = (1, 1, 1, 0) has weight 3 and is {2}-dominating
    let f : Fin 4 → ℕ := fun i => if i.val = 3 then 0 else 1
    have hf : IsTwoDomFun cycle4 f := by
      intro v; fin_cases v <;> decide
    have hsum : ∑ v : Fin 4, f v = 3 := by decide
    calc twoDomNum cycle4 ≤ ∑ v : Fin 4, f v := twoDomNum_le_sum hf
      _ = 3 := hsum
  · -- Lower bound: double counting gives 8 ≤ 3 * ∑ f, so 3 ≤ ∑ f
    obtain ⟨f, hf, hsum⟩ := exists_min_twoDomFun cycle4
    have h1 : 8 ≤ ∑ v : Fin 4, (f v + ∑ u ∈ openNbhd cycle4 v, f u) := by
      calc 8 = ∑ _v : Fin 4, 2 := by decide
        _ ≤ ∑ v : Fin 4, (f v + ∑ u ∈ openNbhd cycle4 v, f u) :=
            Finset.sum_le_sum (fun v _ => hf v)
    have h2 : ∑ v : Fin 4, (f v + ∑ u ∈ openNbhd cycle4 v, f u) = 3 * ∑ u : Fin 4, f u := by
      have hnb : ∑ v : Fin 4, ∑ u ∈ openNbhd cycle4 v, f u = 2 * ∑ u : Fin 4, f u := by
        calc ∑ v : Fin 4, ∑ u ∈ openNbhd cycle4 v, f u
            = ∑ v : Fin 4, ∑ u : Fin 4, if cycle4.Adj v u then f u else 0 := by
                apply Finset.sum_congr rfl; intro v _
                rw [← Finset.sum_filter]; rfl
          _ = ∑ u : Fin 4, ∑ v : Fin 4, if cycle4.Adj v u then f u else 0 := Finset.sum_comm
          _ = ∑ u : Fin 4, (openNbhd cycle4 u).card * f u := by
                apply Finset.sum_congr rfl; intro u _
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                have hfilt : Finset.univ.filter (fun v => cycle4.Adj v u) = openNbhd cycle4 u := by
                  ext v; simp [openNbhd, cycle4.adj_comm]
                rw [hfilt]
          _ = ∑ u : Fin 4, 2 * f u := by
                apply Finset.sum_congr rfl; intro u _; rw [cycle4_deg u]
          _ = 2 * ∑ u : Fin 4, f u := by rw [← Finset.mul_sum]
      rw [Finset.sum_add_distrib, hnb]
      omega
    omega

/-- Sharp universal lower bound for $C_4$:
$8\gamma(G) \le 3\gamma_{\{2\}}(G \square C_4)$ for every finite simple graph $G$. -/
theorem twoDom_boxProd_cycle4_ge (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G □ cycle4).Adj] :
    8 * domNum G ≤ 3 * twoDomNum (G □ cycle4) := by
  have h := twoDom_boxProd_ge_of_regular G cycle4 (d := 2) le_rfl cycle4_deg
  have hcard : (Fintype.card (Fin 4) : ℝ) = 4 := by norm_num
  rw [hcard] at h
  have hreal : (8 : ℝ) * (domNum G : ℝ) ≤ 3 * (twoDomNum (G □ cycle4) : ℝ) := by
    norm_num at h
    linarith
  exact_mod_cast hreal

/-! ### The Parameterized Counterexample Family $G_{2m}$ -/

/-- Ordered pairs `a < b` in `Fin (2 * m)`. -/
abbrev OrdPair (m : ℕ) := { p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2 }

/-- Vertices of the gadget graph $G_{2m}$:
- `inl (false, a)` for $a \in X$ ($2m$ vertices)
- `inl (true, b)` for $b \in Y$ ($2m$ vertices)
- `inr (px, py)` for each pair $px \in \binom{X}{2}$ and $py \in \binom{Y}{2}$. -/
abbrev GadgetVert (m : ℕ) := (Bool × Fin (2 * m)) ⊕ (OrdPair m × OrdPair m)

/-- Partner vertex in the perfect matching of `Fin (2 * m)` pairing `2k ↔ 2k + 1`. -/
def partner {m : ℕ} (a : Fin (2 * m)) : Fin (2 * m) :=
  if h : a.val % 2 = 0 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩

lemma partner_ne {m : ℕ} (a : Fin (2 * m)) : partner a ≠ a := by
  unfold partner
  split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

lemma partner_div_two {m : ℕ} (a : Fin (2 * m)) : (partner a).val / 2 = a.val / 2 := by
  unfold partner
  split_ifs with h <;> dsimp <;> omega

lemma eq_partner_of_div_two {m : ℕ} {a b : Fin (2 * m)}
    (hdiv : a.val / 2 = b.val / 2) (hne : a ≠ b) : b = partner a := by
  apply Fin.ext
  unfold partner
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  split_ifs with h <;> dsimp <;> omega

/-- The counterexample gadget graph $G_{2m}$. -/
def gadgetC4 (m : ℕ) : SimpleGraph (GadgetVert m) where
  Adj u v := match u, v with
    | Sum.inl (b₁, a₁), Sum.inl (b₂, a₂) =>
        b₁ = b₂ ∧ a₁.val / 2 = a₂.val / 2 ∧ a₁ ≠ a₂
    | Sum.inl (false, a), Sum.inr (px, _) =>
        a = px.1.1 ∨ a = px.1.2
    | Sum.inl (true, b), Sum.inr (_, py) =>
        b = py.1.1 ∨ b = py.1.2
    | Sum.inr (px, _), Sum.inl (false, a) =>
        a = px.1.1 ∨ a = px.1.2
    | Sum.inr (_, py), Sum.inl (true, b) =>
        b = py.1.1 ∨ b = py.1.2
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v => by
    cases u with
    | inl p =>
      rcases p with ⟨b₁, a₁⟩
      cases v with
      | inl q =>
        rcases q with ⟨b₂, a₂⟩
        rintro ⟨rfl, hdiv, hne⟩
        exact ⟨rfl, hdiv.symm, hne.symm⟩
      | inr z =>
        rcases z with ⟨px, py⟩
        cases b₁ <;> exact id
    | inr z =>
      rcases z with ⟨px, py⟩
      cases v with
      | inl q =>
        rcases q with ⟨b₂, a₂⟩
        cases b₂ <;> exact id
      | inr _ => exact id⟩
  loopless := ⟨fun u => by
    cases u with
    | inl p => rcases p with ⟨_, _⟩; simp
    | inr _ => simp⟩

instance (m : ℕ) : DecidableRel (gadgetC4 m).Adj :=
  fun u v => by
    cases u with
    | inl p =>
      rcases p with ⟨b₁, a₁⟩
      cases v with
      | inl q =>
        rcases q with ⟨b₂, a₂⟩
        dsimp [gadgetC4]; infer_instance
      | inr z =>
        rcases z with ⟨px, py⟩
        cases b₁ <;> dsimp [gadgetC4] <;> infer_instance
    | inr z =>
      rcases z with ⟨px, py⟩
      cases v with
      | inl q =>
        rcases q with ⟨b₂, a₂⟩
        cases b₂ <;> dsimp [gadgetC4] <;> infer_instance
      | inr _ =>
        dsimp [gadgetC4]; infer_instance

instance (m : ℕ) : DecidableRel (gadgetC4 m □ cycle4).Adj :=
  fun x y => by
    rw [SimpleGraph.boxProd_adj]
    infer_instance

/-- Upper bound: $\gamma_{\{2\}}(G_{2m} \square C_4) \le 8m$ for every $m \ge 0$. -/
theorem twoDomNum_gadgetC4_boxProd_cycle4_le (m : ℕ) :
    twoDomNum (gadgetC4 m □ cycle4) ≤ 8 * m := by
  let f : GadgetVert m × Fin 4 → ℕ := fun p => match p.1 with
    | Sum.inl (false, _) => if p.2.val % 2 = 0 then 1 else 0
    | Sum.inl (true, _)  => if p.2.val % 2 = 1 then 1 else 0
    | Sum.inr _          => 0
  have hf : IsTwoDomFun (gadgetC4 m □ cycle4) f := by
    intro ⟨u, c⟩
    rw [sum_openNbhd_boxProd (gadgetC4 m) cycle4 f u c]
    cases u with
    | inl p =>
      rcases p with ⟨b, a⟩
      cases b
      · -- u = inl (false, a)
        by_cases hc : c.val % 2 = 0
        · -- f(u, c) = 1 and partner has f = 1
          have hpart_mem : Sum.inl (false, partner a) ∈ openNbhd (gadgetC4 m) (Sum.inl (false, a)) := by
            rw [mem_openNbhd]
            exact ⟨rfl, (partner_div_two a).symm, (partner_ne a).symm⟩
          have h1 : f (Sum.inl (false, partner a), c) ≤
              ∑ g' ∈ openNbhd (gadgetC4 m) (Sum.inl (false, a)), f (g', c) :=
            Finset.single_le_sum (f := fun g' => f (g', c)) (fun _ _ => Nat.zero_le _) hpart_mem
          have hfa : f (Sum.inl (false, a), c) = 1 := by simp [f, hc]
          have hfp : f (Sum.inl (false, partner a), c) = 1 := by simp [f, hc]
          omega
        · -- c is odd (1 or 3); both C4-neighbors are even and have f = 1
          have hH : ∑ h' ∈ openNbhd cycle4 c, f (Sum.inl (false, a), h') = 2 := by
            have haux : ∀ c : Fin 4, c.val % 2 ≠ 0 →
                ∑ h' ∈ openNbhd cycle4 c, (if h'.val % 2 = 0 then 1 else 0) = 2 := by decide
            exact haux c hc
          omega
      · -- u = inl (true, a)
        by_cases hc : c.val % 2 = 1
        · have hpart_mem : Sum.inl (true, partner a) ∈ openNbhd (gadgetC4 m) (Sum.inl (true, a)) := by
            rw [mem_openNbhd]
            exact ⟨rfl, (partner_div_two a).symm, (partner_ne a).symm⟩
          have h1 : f (Sum.inl (true, partner a), c) ≤
              ∑ g' ∈ openNbhd (gadgetC4 m) (Sum.inl (true, a)), f (g', c) :=
            Finset.single_le_sum (f := fun g' => f (g', c)) (fun _ _ => Nat.zero_le _) hpart_mem
          have hfa : f (Sum.inl (true, a), c) = 1 := by simp [f, hc]
          have hfp : f (Sum.inl (true, partner a), c) = 1 := by simp [f, hc]
          omega
        · have hH : ∑ h' ∈ openNbhd cycle4 c, f (Sum.inl (true, a), h') = 2 := by
            have haux : ∀ c : Fin 4, c.val % 2 ≠ 1 →
                ∑ h' ∈ openNbhd cycle4 c, (if h'.val % 2 = 1 then 1 else 0) = 2 := by decide
            exact haux c hc
          omega
    | inr z =>
      rcases z with ⟨px, py⟩
      by_cases hc : c.val % 2 = 0
      · -- two distinct X-neighbors px.1.1 and px.1.2
        have h1m : Sum.inl (false, px.1.1) ∈ openNbhd (gadgetC4 m) (Sum.inr (px, py)) := by
          rw [mem_openNbhd]; exact Or.inl rfl
        have h2m : Sum.inl (false, px.1.2) ∈ openNbhd (gadgetC4 m) (Sum.inr (px, py)) := by
          rw [mem_openNbhd]; exact Or.inr rfl
        have hne : (Sum.inl (false, px.1.1) : GadgetVert m) ≠ Sum.inl (false, px.1.2) := by
          intro heq
          have hlt := px.2
          have := (Prod.mk.inj (Sum.inl.inj heq)).2
          exact ne_of_lt hlt this
        have hsub : ({Sum.inl (false, px.1.1), Sum.inl (false, px.1.2)} : Finset (GadgetVert m)) ⊆
            openNbhd (gadgetC4 m) (Sum.inr (px, py)) := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun g' => f (g', c)) hsub
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne] at hle
        have hf1 : f (Sum.inl (false, px.1.1), c) = 1 := by simp [f, hc]
        have hf2 : f (Sum.inl (false, px.1.2), c) = 1 := by simp [f, hc]
        omega
      · -- c is odd: two distinct Y-neighbors py.1.1 and py.1.2
        have hc1 : c.val % 2 = 1 := by omega
        have h1m : Sum.inl (true, py.1.1) ∈ openNbhd (gadgetC4 m) (Sum.inr (px, py)) := by
          rw [mem_openNbhd]; exact Or.inl rfl
        have h2m : Sum.inl (true, py.1.2) ∈ openNbhd (gadgetC4 m) (Sum.inr (px, py)) := by
          rw [mem_openNbhd]; exact Or.inr rfl
        have hne : (Sum.inl (true, py.1.1) : GadgetVert m) ≠ Sum.inl (true, py.1.2) := by
          intro heq
          have hlt := py.2
          have := (Prod.mk.inj (Sum.inl.inj heq)).2
          exact ne_of_lt hlt this
        have hsub : ({Sum.inl (true, py.1.1), Sum.inl (true, py.1.2)} : Finset (GadgetVert m)) ⊆
            openNbhd (gadgetC4 m) (Sum.inr (px, py)) := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun g' => f (g', c)) hsub
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne] at hle
        have hf1 : f (Sum.inl (true, py.1.1), c) = 1 := by simp [f, hc1]
        have hf2 : f (Sum.inl (true, py.1.2), c) = 1 := by simp [f, hc1]
        omega
  have hsum : ∑ p : GadgetVert m × Fin 4, f p = 8 * m := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hzero : ∑ z : OrdPair m × OrdPair m, ∑ c : Fin 4, f (Sum.inr z, c) = 0 := by
      simp [f]
    rw [hzero, add_zero, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∀ a : Fin (2 * m), ∑ c : Fin 4, f (Sum.inl (false, a), c) = 2 := fun _ =>
      show (∑ c : Fin 4, if c.val % 2 = 0 then 1 else 0) = 2 by decide
    have htrue : ∀ a : Fin (2 * m), ∑ c : Fin 4, f (Sum.inl (true, a), c) = 2 := fun _ =>
      show (∑ c : Fin 4, if c.val % 2 = 1 then 1 else 0) = 2 by decide
    simp_rw [hfalse, htrue]
    simp
    omega
  calc twoDomNum (gadgetC4 m □ cycle4)
      ≤ ∑ p : GadgetVert m × Fin 4, f p := twoDomNum_le_sum hf
    _ = 8 * m := hsum

/-- Number of ordered pairs `(a, b)` with `a < b` inside a subset `S ⊆ Fin (2 * m)` is `|S|.choose 2`. -/
private lemma card_ordPair_subset {m : ℕ} (S : Finset (Fin (2 * m))) :
    2 * (Finset.univ.filter (fun p : OrdPair m => p.1.1 ∈ S ∧ p.1.2 ∈ S)).card =
      S.card * (S.card - 1) := by
  let P := Finset.univ.filter (fun p : OrdPair m => p.1.1 ∈ S ∧ p.1.2 ∈ S)
  let Off := (S ×ˢ S).filter (fun q : Fin (2 * m) × Fin (2 * m) => q.1 ≠ q.2)
  let Lt := (S ×ˢ S).filter (fun q : Fin (2 * m) × Fin (2 * m) => q.1 < q.2)
  let Gt := (S ×ˢ S).filter (fun q : Fin (2 * m) × Fin (2 * m) => q.2 < q.1)
  have hP_Lt : P.card = Lt.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_product.mpr hp', p.2⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro q hq
      rcases mem_filter.mp hq with ⟨hqS, hlt⟩
      exact ⟨⟨q, hlt⟩, mem_filter.mpr ⟨mem_univ _, mem_product.mp hqS⟩, rfl⟩
  have hLt_Gt : Lt.card = Gt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      rcases mem_filter.mp hq with ⟨hqS, hlt⟩
      rcases mem_product.mp hqS with ⟨h1, h2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro q₁ _ q₂ _ h
      rcases Prod.mk.inj h with ⟨h2, h1⟩
      exact Prod.ext h1 h2
    · intro q hq
      rcases mem_filter.mp hq with ⟨hqS, hgt⟩
      rcases mem_product.mp hqS with ⟨h1, h2⟩
      exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hgt⟩, by simp⟩
  have hOff_eq : Off = Lt ∪ Gt := by
    ext q
    simp only [Off, Lt, Gt, mem_union, mem_filter]
    constructor
    · rintro ⟨hq, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, h⟩
    · rintro (⟨hq, h⟩ | ⟨hq, h⟩)
      · exact ⟨hq, ne_of_lt h⟩
      · exact ⟨hq, ne_of_gt h⟩
  have hdisj : Disjoint Lt Gt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact not_lt_of_gt (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hDiag : ((S ×ˢ S).filter (fun q => q.1 = q.2)).card = S.card := by
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq; exact (mem_product.mp (mem_filter.mp hq).1).1
    · intro q₁ h₁ q₂ h₂ h
      have heq1 : q₁.1 = q₁.2 := (mem_filter.mp h₁).2
      have heq2 : q₂.1 = q₂.2 := (mem_filter.mp h₂).2
      exact Prod.ext h (by rw [← heq1, h, heq2])
    · intro a ha
      exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hpart : Off.card + ((S ×ˢ S).filter (fun q => q.1 = q.2)).card = (S ×ˢ S).card := by
    have hu : Off ∪ (S ×ˢ S).filter (fun q => q.1 = q.2) = S ×ˢ S := by
      ext q; simp only [Off, mem_union, mem_filter]; tauto
    have hd : Disjoint Off ((S ×ˢ S).filter (fun q => q.1 = q.2)) := by
      rw [Finset.disjoint_left]; intro q h1 h2; exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd, hu]
  rw [hOff_eq, Finset.card_union_of_disjoint hdisj, ← hLt_Gt, ← hP_Lt, hDiag,
      Finset.card_product] at hpart
  have hmul : S.card * S.card = S.card * (S.card - 1) + S.card := by
    cases h : S.card with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  change 2 * P.card = S.card * (S.card - 1)
  omega

/-- Lower bound: $3m - 1 \le \gamma(G_{2m})$ for all $m \ge 2$. -/
theorem domNum_gadgetC4_ge {m : ℕ} (hm : 2 ≤ m) :
    3 * m - 1 ≤ domNum (gadgetC4 m) := by
  obtain ⟨D, hD_dom, hD_card⟩ := exists_min_domSet (gadgetC4 m)
  rw [← hD_card]
  let Xset : Finset (GadgetVert m) := Finset.univ.image (fun a : Fin (2 * m) => Sum.inl (false, a))
  let Yset : Finset (GadgetVert m) := Finset.univ.image (fun b : Fin (2 * m) => Sum.inl (true, b))
  let Zset : Finset (GadgetVert m) := Finset.univ.image (fun z : OrdPair m × OrdPair m => Sum.inr z)
  let MX : Finset (Fin (2 * m)) := Finset.univ.filter (fun a => Sum.inl (false, a) ∉ D)
  let MY : Finset (Fin (2 * m)) := Finset.univ.filter (fun b => Sum.inl (true, b) ∉ D)
  have hDX_card : (D ∩ Xset).card + MX.card = 2 * m := by
    have hbij : (D ∩ Xset).card = (Finset.univ.filter (fun a : Fin (2 * m) => Sum.inl (false, a) ∈ D)).card := by
      refine Finset.card_bij (fun u _ => match u with | Sum.inl (_, a) => a | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
      · intro u hu
        rcases mem_inter.mp hu with ⟨huD, huX⟩
        rcases mem_image.mp huX with ⟨a, _, rfl⟩
        exact mem_filter.mpr ⟨mem_univ a, huD⟩
      · intro u₁ hu₁ u₂ hu₂ h
        rcases mem_image.mp (mem_inter.mp hu₁).2 with ⟨a₁, _, rfl⟩
        rcases mem_image.mp (mem_inter.mp hu₂).2 with ⟨a₂, _, rfl⟩
        dsimp at h; rw [h]
      · intro a ha
        exact ⟨Sum.inl (false, a), mem_inter.mpr ⟨(mem_filter.mp ha).2, mem_image_of_mem _ (mem_univ a)⟩, rfl⟩
    rw [hbij]
    have hdisj : Disjoint (Finset.univ.filter (fun a : Fin (2 * m) => Sum.inl (false, a) ∈ D)) MX := by
      rw [Finset.disjoint_left]; intro a ha1 ha2; exact (mem_filter.mp ha2).2 (mem_filter.mp ha1).2
    have hunion : Finset.univ.filter (fun a : Fin (2 * m) => Sum.inl (false, a) ∈ D) ∪ MX = Finset.univ := by
      ext a; simp only [MX, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hDY_card : (D ∩ Yset).card + MY.card = 2 * m := by
    have hbij : (D ∩ Yset).card = (Finset.univ.filter (fun b : Fin (2 * m) => Sum.inl (true, b) ∈ D)).card := by
      refine Finset.card_bij (fun u _ => match u with | Sum.inl (_, b) => b | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
      · intro u hu
        rcases mem_inter.mp hu with ⟨huD, huY⟩
        rcases mem_image.mp huY with ⟨b, _, rfl⟩
        exact mem_filter.mpr ⟨mem_univ b, huD⟩
      · intro u₁ hu₁ u₂ hu₂ h
        rcases mem_image.mp (mem_inter.mp hu₁).2 with ⟨b₁, _, rfl⟩
        rcases mem_image.mp (mem_inter.mp hu₂).2 with ⟨b₂, _, rfl⟩
        dsimp at h; rw [h]
      · intro b hb
        exact ⟨Sum.inl (true, b), mem_inter.mpr ⟨(mem_filter.mp hb).2, mem_image_of_mem _ (mem_univ b)⟩, rfl⟩
    rw [hbij]
    have hdisj : Disjoint (Finset.univ.filter (fun b : Fin (2 * m) => Sum.inl (true, b) ∈ D)) MY := by
      rw [Finset.disjoint_left]; intro b hb1 hb2; exact (mem_filter.mp hb2).2 (mem_filter.mp hb1).2
    have hunion : Finset.univ.filter (fun b : Fin (2 * m) => Sum.inl (true, b) ∈ D) ∪ MY = Finset.univ := by
      ext b; simp only [MY, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hXY_disj : Disjoint Xset Yset := by
    rw [Finset.disjoint_left]
    intro u huX huY
    rcases mem_image.mp huX with ⟨a, _, rfl⟩
    rcases mem_image.mp huY with ⟨b, _, h⟩
    simp at h
  have hXZ_disj : Disjoint Xset Zset := by
    rw [Finset.disjoint_left]
    intro u huX huZ
    rcases mem_image.mp huX with ⟨a, _, rfl⟩
    rcases mem_image.mp huZ with ⟨z, _, h⟩
    simp at h
  have hYZ_disj : Disjoint Yset Zset := by
    rw [Finset.disjoint_left]
    intro u huY huZ
    rcases mem_image.mp huY with ⟨b, _, rfl⟩
    rcases mem_image.mp huZ with ⟨z, _, h⟩
    simp at h
  by_cases hboth : 2 ≤ MX.card ∧ 2 ≤ MY.card
  · -- Case 1: p ≥ 2 and q ≥ 2; all missed-pair zero vertices lie in D
    let PX := Finset.univ.filter (fun px : OrdPair m => px.1.1 ∈ MX ∧ px.1.2 ∈ MX)
    let PY := Finset.univ.filter (fun py : OrdPair m => py.1.1 ∈ MY ∧ py.1.2 ∈ MY)
    let Zmiss : Finset (GadgetVert m) := (PX ×ˢ PY).image Sum.inr
    have hZmiss_sub : Zmiss ⊆ D ∩ Zset := by
      intro u hu
      rcases mem_image.mp hu with ⟨⟨px, py⟩, hmem, rfl⟩
      rcases mem_product.mp hmem with ⟨hpx, hpy⟩
      have hpx1 : Sum.inl (false, px.1.1) ∉ D := (mem_filter.mp (mem_filter.mp hpx).2.1).2
      have hpx2 : Sum.inl (false, px.1.2) ∉ D := (mem_filter.mp (mem_filter.mp hpx).2.2).2
      have hpy1 : Sum.inl (true, py.1.1) ∉ D := (mem_filter.mp (mem_filter.mp hpy).2.1).2
      have hpy2 : Sum.inl (true, py.1.2) ∉ D := (mem_filter.mp (mem_filter.mp hpy).2.2).2
      refine mem_inter.mpr ⟨?_, mem_image_of_mem _ (mem_univ _)⟩
      obtain ⟨d, hdD, hcov⟩ := mem_closedNbhdSet.mp (hD_dom (mem_univ (Sum.inr (px, py))))
      rw [mem_closedNbhd] at hcov
      rcases hcov with rfl | hadj
      · exact hdD
      · cases d with
        | inl q =>
          rcases q with ⟨b, a⟩
          cases b
          · rcases hadj with rfl | rfl
            · exact (hpx1 hdD).elim
            · exact (hpx2 hdD).elim
          · rcases hadj with rfl | rfl
            · exact (hpy1 hdD).elim
            · exact (hpy2 hdD).elim
        | inr _ => simp [gadgetC4] at hadj
    have hZmiss_card : Zmiss.card = PX.card * PY.card := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_product]
    have hD_ge : (D ∩ Xset).card + (D ∩ Yset).card + (D ∩ Zset).card ≤ D.card := by
      have hsub : (D ∩ Xset) ∪ (D ∩ Yset) ∪ (D ∩ Zset) ⊆ D := by
        intro u hu
        simp only [mem_union, mem_inter] at hu
        rcases hu with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      have hd1 : Disjoint (D ∩ Xset) (D ∩ Yset) :=
        hXY_disj.mono inter_subset_right inter_subset_right
      have hd2 : Disjoint ((D ∩ Xset) ∪ (D ∩ Yset)) (D ∩ Zset) :=
        Finset.disjoint_union_left.mpr
          ⟨hXZ_disj.mono inter_subset_right inter_subset_right,
           hYZ_disj.mono inter_subset_right inter_subset_right⟩
      calc (D ∩ Xset).card + (D ∩ Yset).card + (D ∩ Zset).card
          = ((D ∩ Xset) ∪ (D ∩ Yset) ∪ (D ∩ Zset)).card := by
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
        _ ≤ D.card := Finset.card_le_card hsub
    have hPX : 2 * PX.card = MX.card * (MX.card - 1) := card_ordPair_subset MX
    have hPY : 2 * PY.card = MY.card * (MY.card - 1) := card_ordPair_subset MY
    have hPX_ge : MX.card - 1 ≤ PX.card := by
      have hp := hboth.1
      have : 2 * (MX.card - 1) ≤ MX.card * (MX.card - 1) := Nat.mul_le_mul_right _ hp
      omega
    have hPY_ge : MY.card - 1 ≤ PY.card := by
      have hq := hboth.2
      have : 2 * (MY.card - 1) ≤ MY.card * (MY.card - 1) := Nat.mul_le_mul_right _ hq
      omega
    have hprod_ge : MX.card + MY.card ≤ PX.card * PY.card + 3 := by
      have ha : 1 ≤ PX.card := by omega
      have hb : 1 ≤ PY.card := by omega
      have h1 : (PX.card - 1) * (PY.card - 1) + PX.card + PY.card = PX.card * PY.card + 1 := by
        zify [ha, hb]; ring
      omega
    have hDZ_ge : PX.card * PY.card ≤ (D ∩ Zset).card := by
      rw [← hZmiss_card]; exact Finset.card_le_card hZmiss_sub
    omega
  · -- Case 2: MX.card ≤ 1 or MY.card ≤ 1
    have hor : MX.card ≤ 1 ∨ MY.card ≤ 1 := by omega
    rcases hor with hp | hq
    · -- p ≤ 1: D ∩ X has size ≥ 2m - 1 and dominates nothing in Y;
      -- each vertex of D \ X dominates at most 2 vertices of Y
      have hY_cov : Yset ⊆ (D \ Xset).biUnion (fun d => closedNbhd (gadgetC4 m) d ∩ Yset) := by
        intro y hyY
        obtain ⟨d, hdD, hcov⟩ := mem_closedNbhdSet.mp (hD_dom (mem_univ y))
        have hd_notX : d ∉ Xset := by
          intro hdX
          rcases mem_image.mp hyY with ⟨b, _, rfl⟩
          rcases mem_image.mp hdX with ⟨a, _, rfl⟩
          rw [mem_closedNbhd] at hcov
          rcases hcov with h | h <;> simp [gadgetC4] at h
        exact mem_biUnion.mpr ⟨d, mem_sdiff.mpr ⟨hdD, hd_notX⟩, mem_inter.mpr ⟨hcov, hyY⟩⟩
      have hdegY : ∀ d ∈ D \ Xset, (closedNbhd (gadgetC4 m) d ∩ Yset).card ≤ 2 := by
        intro d hd
        cases d with
        | inl q =>
          rcases q with ⟨b, a⟩
          cases b
          · exfalso
            exact (mem_sdiff.mp hd).2 (mem_image_of_mem _ (mem_univ a))
          · have hsub : closedNbhd (gadgetC4 m) (Sum.inl (true, a)) ∩ Yset ⊆
                ({Sum.inl (true, a), Sum.inl (true, partner a)} : Finset (GadgetVert m)) := by
              intro u hu
              rcases mem_inter.mp hu with ⟨hcov, huY⟩
              rcases mem_image.mp huY with ⟨b', _, rfl⟩
              rw [mem_closedNbhd] at hcov
              simp only [mem_insert, mem_singleton]
              rcases hcov with heq | hadj
              · exact Or.inl heq
              · rcases hadj with ⟨_, hdiv, hne⟩
                exact Or.inr (congrArg (fun x => Sum.inl (true, x)) (eq_partner_of_div_two hdiv hne))
            exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        | inr z =>
          rcases z with ⟨px, py⟩
          have hsub : closedNbhd (gadgetC4 m) (Sum.inr (px, py)) ∩ Yset ⊆
              ({Sum.inl (true, py.1.1), Sum.inl (true, py.1.2)} : Finset (GadgetVert m)) := by
            intro u hu
            rcases mem_inter.mp hu with ⟨hcov, huY⟩
            rcases mem_image.mp huY with ⟨b', _, rfl⟩
            rw [mem_closedNbhd] at hcov
            simp only [mem_insert, mem_singleton]
            rcases hcov with heq | hadj
            · simp at heq
            · rcases hadj with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hY_card : Yset.card = 2 * m := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Sum.inl.inj h)).2)]
        simp
      have hbound : 2 * m ≤ 2 * (D \ Xset).card := by
        calc 2 * m = Yset.card := hY_card.symm
          _ ≤ ((D \ Xset).biUnion (fun d => closedNbhd (gadgetC4 m) d ∩ Yset)).card :=
              Finset.card_le_card hY_cov
          _ ≤ ∑ d ∈ D \ Xset, (closedNbhd (gadgetC4 m) d ∩ Yset).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ D \ Xset, 2 := Finset.sum_le_sum hdegY
          _ = 2 * (D \ Xset).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hD_split : (D \ Xset).card + (D ∩ Xset).card = D.card := by
        rw [← Finset.card_union_of_disjoint (disjoint_sdiff_inter D Xset), sdiff_union_inter]
      omega
    · -- q ≤ 1: symmetric argument with X and Y swapped
      have hX_cov : Xset ⊆ (D \ Yset).biUnion (fun d => closedNbhd (gadgetC4 m) d ∩ Xset) := by
        intro x hxX
        obtain ⟨d, hdD, hcov⟩ := mem_closedNbhdSet.mp (hD_dom (mem_univ x))
        have hd_notY : d ∉ Yset := by
          intro hdY
          rcases mem_image.mp hxX with ⟨a, _, rfl⟩
          rcases mem_image.mp hdY with ⟨b, _, rfl⟩
          rw [mem_closedNbhd] at hcov
          rcases hcov with h | h <;> simp [gadgetC4] at h
        exact mem_biUnion.mpr ⟨d, mem_sdiff.mpr ⟨hdD, hd_notY⟩, mem_inter.mpr ⟨hcov, hxX⟩⟩
      have hdegX : ∀ d ∈ D \ Yset, (closedNbhd (gadgetC4 m) d ∩ Xset).card ≤ 2 := by
        intro d hd
        cases d with
        | inl q =>
          rcases q with ⟨b, a⟩
          cases b
          · have hsub : closedNbhd (gadgetC4 m) (Sum.inl (false, a)) ∩ Xset ⊆
                ({Sum.inl (false, a), Sum.inl (false, partner a)} : Finset (GadgetVert m)) := by
              intro u hu
              rcases mem_inter.mp hu with ⟨hcov, huX⟩
              rcases mem_image.mp huX with ⟨a', _, rfl⟩
              rw [mem_closedNbhd] at hcov
              simp only [mem_insert, mem_singleton]
              rcases hcov with heq | hadj
              · exact Or.inl heq
              · rcases hadj with ⟨_, hdiv, hne⟩
                exact Or.inr (congrArg (fun x => Sum.inl (false, x)) (eq_partner_of_div_two hdiv hne))
            exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
          · exfalso
            exact (mem_sdiff.mp hd).2 (mem_image_of_mem _ (mem_univ a))
        | inr z =>
          rcases z with ⟨px, py⟩
          have hsub : closedNbhd (gadgetC4 m) (Sum.inr (px, py)) ∩ Xset ⊆
              ({Sum.inl (false, px.1.1), Sum.inl (false, px.1.2)} : Finset (GadgetVert m)) := by
            intro u hu
            rcases mem_inter.mp hu with ⟨hcov, huX⟩
            rcases mem_image.mp huX with ⟨a', _, rfl⟩
            rw [mem_closedNbhd] at hcov
            simp only [mem_insert, mem_singleton]
            rcases hcov with heq | hadj
            · simp at heq
            · rcases hadj with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hX_card : Xset.card = 2 * m := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Sum.inl.inj h)).2)]
        simp
      have hbound : 2 * m ≤ 2 * (D \ Yset).card := by
        calc 2 * m = Xset.card := hX_card.symm
          _ ≤ ((D \ Yset).biUnion (fun d => closedNbhd (gadgetC4 m) d ∩ Xset)).card :=
              Finset.card_le_card hX_cov
          _ ≤ ∑ d ∈ D \ Yset, (closedNbhd (gadgetC4 m) d ∩ Xset).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ D \ Yset, 2 := Finset.sum_le_sum hdegX
          _ = 2 * (D \ Yset).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hD_split : (D \ Yset).card + (D ∩ Yset).card = D.card := by
        rw [← Finset.card_union_of_disjoint (disjoint_sdiff_inter D Yset), sdiff_union_inter]
      omega

/-- **Theorem 5 (Refutation of $\gamma_{\{2\}}(G \square C_4) \ge \gamma(G)\gamma_{\{2\}}(C_4)$):**
For every $m \ge 4$, $\gamma_{\{2\}}(G_{2m} \square C_4) < \gamma(G_{2m}) \cdot \gamma_{\{2\}}(C_4)$. -/
theorem conjectureS_refutation_family {m : ℕ} (hm : 4 ≤ m) :
    twoDomNum (gadgetC4 m □ cycle4) < domNum (gadgetC4 m) * twoDomNum cycle4 := by
  have h1 := twoDomNum_gadgetC4_boxProd_cycle4_le m
  have h2 := domNum_gadgetC4_ge (m := m) (by omega)
  have h3 := twoDomNum_cycle4
  rw [h3]
  omega

/-- Explicit concrete refutation at $m = 4$ ($N = 8$, $|V(G_8)| = 800$):
$\gamma_{\{2\}}(G_8 \square C_4) \le 32 < 33 \le \gamma(G_8) \cdot \gamma_{\{2\}}(C_4)$. -/
theorem conjectureS_refutation_cycle4 :
    ∃ (G : SimpleGraph (GadgetVert 4)) (_ : DecidableRel G.Adj)
      (_ : DecidableRel (G □ cycle4).Adj),
      twoDomNum (G □ cycle4) < domNum G * twoDomNum cycle4 :=
  ⟨gadgetC4 4, inferInstance, inferInstance, conjectureS_refutation_family le_rfl⟩

end BHK2
