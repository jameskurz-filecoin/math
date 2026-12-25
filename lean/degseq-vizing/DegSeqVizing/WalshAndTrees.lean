module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
# Walsh Star-Level Annihilation, `P₄` Witness, and Regular-Graph Tree Identities (`DegSeqVizing.WalshAndTrees`)

Formalizes **Propositions 2.2 and 2.3** of Paper 12 (Section 2.1) directly on Mathlib `SimpleGraph`:

1. **Proposition 2 (Exact Walsh Star-Level & `2K₂` Annihilation):**
   - Orthonormal edge basis `χ_e(H) ∈ {-√(p/q), √(q/p)}` with `E[χ_e] = 0` and `E[χ_e²] = 1`.
   - Exact Krawtchouk polynomial formula for the `r`-star Walsh count `Ψ_{K_{1,r}}(H)` for
     every `r ≥ 1`, proving `Ψ_{K_2}`, `Ψ_{K_{1,r}}` (`r ≥ 1`), and `Ψ_{2K_2}` are **exact
     functions of the degree sequence** `v ↦ H.degree v`.
   - Exact identity `Ψ_{K_2}(H)² = ∑_e χ_e(H)² + 2 Ψ_{K_{1,2}}(H) + 2 Ψ_{2K_2}(H)`.
   - Exact orthogonality in `L²(G(n,p))`: `⟨X - E[X | D], Ψ_S⟩ = 0` for every `X : SimpleGraph V → ℝ`
     and every `S ∈ {K_2, K_{1,r} (r ≥ 1), 2K_2}`.
   - General exact difference formula for ANY two graphs `H₁, H₂` with identical degree sequences:
     `Ψ_{P₄}(H₁) - Ψ_{P₄}(H₂) = (1/2) (b - a)³ (injP4 H₁ - injP4 H₂)`.
   - Explicit Mathlib `SimpleGraph (Fin 6)` witnesses `graphC6` (`C_6`) and `graph2C3` (`2C_3`)
     having identical degree sequences (`2`-regular on `Fin 6`), distinct `P_4` counts (`injP4 = 12`
     vs `0`, i.e., `6` vs `0` unlabelled `P_4`s), and strictly distinct Walsh counts
     `Ψ_{P_4}(C_6) ≠ Ψ_{P_4}(2C_3)` for every `p ∈ (0, 1)`.

2. **Proposition 3 (Regular-Graph `P_4`/`C_3` Identity & Tree Homomorphism Theorem):**
   - For every `d`-regular finite `SimpleGraph V`, exact identity
     `injP4 G + injC3 G = |V| * d * (d - 1)²` (equivalently `2 N_{P_4}(G) + 6 N_{C_3}(G) = n d (d - 1)²`).
   - For every finite tree `T : SimpleGraph W` (`T.IsTree`) and every `d`-regular finite
     `SimpleGraph V`, exact homomorphism count `Fintype.card (T →g G) = |V| * d^{|W| - 1}`.
-/

@[expose] public section

namespace DegSeqVizing

open Finset
open scoped Classical

section WalshBasis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized Bernoulli edge basis value on an edge (`b = √((1-p)/p)`) vs non-edge (`a = -√(p/(1-p))`). -/
noncomputable def walshEdgeVal (p : ℝ) : ℝ := Real.sqrt ((1 - p) / p)
noncomputable def walshNonEdgeVal (p : ℝ) : ℝ := -Real.sqrt (p / (1 - p))

/-- Orthonormal edge character `χ_{vw}(H)` for `v ≠ w`. -/
noncomputable def chiEdge (p : ℝ) (H : SimpleGraph V) (v w : V) : ℝ :=
  if H.Adj v w then walshEdgeVal p else walshNonEdgeVal p

/-- Non-diagonal unordered pairs (`Sym2 V`) — the `C(n, 2)` potential edges of `K_n`. -/
noncomputable def offDiagSym2 (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

/-- Orthonormal edge character on unordered pairs `e : Sym2 V`. -/
noncomputable def chiSym2 (p : ℝ) (H : SimpleGraph V) (e : Sym2 V) : ℝ :=
  if e ∈ H.edgeSet then walshEdgeVal p else walshNonEdgeVal p

omit [Fintype V] [DecidableEq V] in
lemma chiEdge_symm (p : ℝ) (H : SimpleGraph V) (v w : V) :
    chiEdge p H v w = chiEdge p H w v := by
  simp [chiEdge, H.adj_comm]

omit [Fintype V] [DecidableEq V] in
lemma chiSym2_mk (p : ℝ) (H : SimpleGraph V) (v w : V) :
    chiSym2 p H s(v, w) = chiEdge p H v w := by
  simp [chiSym2, chiEdge, SimpleGraph.mem_edgeSet]

/-- Orthonormality of the single-edge Walsh basis: mean `0` and variance `1`. -/
theorem walshEdge_orthonormal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * walshEdgeVal p + (1 - p) * walshNonEdgeVal p = 0 ∧
    p * (walshEdgeVal p) ^ 2 + (1 - p) * (walshNonEdgeVal p) ^ 2 = 1 := by
  have hq0 : 0 < 1 - p := by linarith
  have h1 : p * walshEdgeVal p = Real.sqrt (p * (1 - p)) := by
    unfold walshEdgeVal
    rw [Real.sqrt_div hq0.le, ← mul_div_assoc]
    have hsp : p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0.le).symm
    have hsp_ne : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp0)
    calc p * Real.sqrt (1 - p) / Real.sqrt p
        = Real.sqrt p * Real.sqrt p * Real.sqrt (1 - p) / Real.sqrt p := by rw [← hsp]
      _ = Real.sqrt p * Real.sqrt (1 - p) := by field_simp [hsp_ne]
      _ = Real.sqrt (p * (1 - p)) := (Real.sqrt_mul hp0.le (1 - p)).symm
  have h2 : (1 - p) * walshNonEdgeVal p = -Real.sqrt (p * (1 - p)) := by
    unfold walshNonEdgeVal
    rw [mul_neg, Real.sqrt_div hp0.le, ← mul_div_assoc]
    have hsq : 1 - p = Real.sqrt (1 - p) * Real.sqrt (1 - p) := (Real.mul_self_sqrt hq0.le).symm
    have hsq_ne : Real.sqrt (1 - p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq0)
    congr 1
    calc (1 - p) * Real.sqrt p / Real.sqrt (1 - p)
        = Real.sqrt (1 - p) * Real.sqrt (1 - p) * Real.sqrt p / Real.sqrt (1 - p) := by rw [← hsq]
      _ = Real.sqrt (1 - p) * Real.sqrt p := by field_simp [hsq_ne]
      _ = Real.sqrt (p * (1 - p)) := by rw [mul_comm, ← Real.sqrt_mul hp0.le (1 - p)]
  refine ⟨by linarith, ?_⟩
  unfold walshEdgeVal walshNonEdgeVal
  rw [neg_sq, Real.sq_sqrt (div_nonneg hq0.le hp0.le), Real.sq_sqrt (div_nonneg hp0.le hq0.le)]
  field_simp [ne_of_gt hp0, ne_of_gt hq0]
  ring

/-- Exact `r`-th elementary symmetric polynomial of incident edge characters at vertex `v`. -/
noncomputable def starElemSym (p : ℝ) (H : SimpleGraph V) (v : V) (r : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ.erase v).powersetCard r, ∏ w ∈ S, chiEdge p H v w

/-- Symmetric star Walsh count `Ψ_{K_{1,r}}(H) = ∑_v e_r(χ_{v·})`. -/
noncomputable def psiStar (p : ℝ) (H : SimpleGraph V) (r : ℕ) : ℝ :=
  ∑ v : V, starElemSym p H v r

/-- Edge-level Walsh count `Ψ_{K_2}(H) = ∑_{e ∈ E(K_n)} χ_e(H)`. -/
noncomputable def psiK2 (p : ℝ) (H : SimpleGraph V) : ℝ :=
  ∑ e ∈ offDiagSym2 V, chiSym2 p H e

/-- Disjoint-edge-pair Walsh count `Ψ_{2K_2}(H) = ∑_{{e₁, e₂} disjoint} χ_{e₁}(H) χ_{e₂}(H)`. -/
noncomputable def psi2K2 (p : ℝ) (H : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ e₁ ∈ offDiagSym2 V,
    ∑ e₂ ∈ (offDiagSym2 V).filter (fun e₂ => ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)),
      chiSym2 p H e₁ * chiSym2 p H e₂

/-- **Exact Krawtchouk formula for `starElemSym`:** depends ONLY on `H.degree v` and `|V|`. -/
theorem starElemSym_eq_krawtchouk (p : ℝ) (H : SimpleGraph V) (v : V) (r : ℕ) :
    starElemSym p H v r =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose (H.degree v) j : ℝ) *
        (Nat.choose (Fintype.card V - 1 - H.degree v) (r - j) : ℝ) *
        (walshEdgeVal p) ^ j * (walshNonEdgeVal p) ^ (r - j) := by
  unfold starElemSym
  set U : Finset V := Finset.univ.erase v
  set N : Finset V := H.neighborFinset v
  have hNU : N ⊆ U := by
    intro w hw
    rw [Finset.mem_erase]
    exact ⟨H.ne_of_adj (SimpleGraph.mem_neighborFinset H v w |>.mp hw).symm, Finset.mem_univ w⟩
  have hNcard : N.card = H.degree v := H.card_neighborFinset_eq_degree (v := v)
  have hMcard : (U \ N).card = Fintype.card V - 1 - H.degree v := by
    rw [Finset.card_sdiff_of_subset hNU, hNcard]
    simp [U]
  have hpart :
      ∑ S ∈ U.powersetCard r, ∏ w ∈ S, chiEdge p H v w =
        ∑ j ∈ Finset.range (r + 1),
          ∑ S ∈ (U.powersetCard r).filter (fun S => (S ∩ N).card = j),
            ∏ w ∈ S, chiEdge p H v w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S ∩ N).card) (t := Finset.range (r + 1))]
    intro S hS
    rw [Finset.mem_range]
    have hle : (S ∩ N).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    rw [(Finset.mem_powersetCard.mp hS).2] at hle
    omega
  rw [hpart]
  apply Finset.sum_congr rfl
  intro j hj
  have hprod : ∀ S ∈ (U.powersetCard r).filter (fun S => (S ∩ N).card = j),
      ∏ w ∈ S, chiEdge p H v w = (walshEdgeVal p) ^ j * (walshNonEdgeVal p) ^ (r - j) := by
    intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hScard⟩, hSN⟩
    have hsplit : S = (S ∩ N) ∪ (S \ N) := by ext w; simp
    have hdisj : Disjoint (S ∩ N) (S \ N) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hcard_sdiff : (S \ N).card = r - j := by
      have hc : (S ∩ N).card + (S \ N).card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hsplit]
      omega
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    have h1 : ∏ w ∈ S ∩ N, chiEdge p H v w = (walshEdgeVal p) ^ j := by
      calc ∏ w ∈ S ∩ N, chiEdge p H v w
          = ∏ _w ∈ S ∩ N, walshEdgeVal p := by
            apply Finset.prod_congr rfl
            intro w hw
            have hadj : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp (Finset.mem_inter.mp hw).2
            simp [chiEdge, hadj]
        _ = (walshEdgeVal p) ^ (S ∩ N).card := Finset.prod_const _
        _ = (walshEdgeVal p) ^ j := by rw [hSN]
    have h2 : ∏ w ∈ S \ N, chiEdge p H v w = (walshNonEdgeVal p) ^ (r - j) := by
      calc ∏ w ∈ S \ N, chiEdge p H v w
          = ∏ _w ∈ S \ N, walshNonEdgeVal p := by
            apply Finset.prod_congr rfl
            intro w hw
            have hnot : ¬ H.Adj v w := by
              intro hadj
              exact (Finset.mem_sdiff.mp hw).2 ((SimpleGraph.mem_neighborFinset H v w).mpr hadj)
            simp [chiEdge, hnot]
        _ = (walshNonEdgeVal p) ^ (S \ N).card := Finset.prod_const _
        _ = (walshNonEdgeVal p) ^ (r - j) := by rw [hcard_sdiff]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul]
  have hfib : ((U.powersetCard r).filter (fun S => (S ∩ N).card = j)).card =
      Nat.choose N.card j * Nat.choose (U \ N).card (r - j) := by
    rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
    refine Finset.card_bij (fun S _ => (S ∩ N, S \ N)) ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS
      rcases hS with ⟨⟨hSU, hScard⟩, hSN⟩
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hSN⟩, ⟨?_, ?_⟩⟩
      · intro w hw
        exact Finset.mem_sdiff.mpr ⟨hSU (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
      · have hsplit : S = (S ∩ N) ∪ (S \ N) := by ext w; simp
        have hdisj : Disjoint (S ∩ N) (S \ N) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hc : (S ∩ N).card + (S \ N).card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj, ← hsplit]
        rw [hSN, hScard] at hc
        exact Nat.eq_sub_of_add_eq' hc
    · intro S₁ _ S₂ _ h
      have h1 : S₁ ∩ N = S₂ ∩ N := congrArg Prod.fst h
      have h2 : S₁ \ N = S₂ \ N := congrArg Prod.snd h
      ext w
      by_cases hw : w ∈ N
      · have : w ∈ S₁ ∩ N ↔ w ∈ S₂ ∩ N := by rw [h1]
        simpa [hw] using this
      · have : w ∈ S₁ \ N ↔ w ∈ S₂ \ N := by rw [h2]
        simpa [hw] using this
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      rcases hAB with ⟨⟨hAN, hAc⟩, ⟨hBUN, hBc⟩⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro w hwA hwB
        exact (Finset.mem_sdiff.mp (hBUN hwB)).2 (hAN hwA)
      have hAB_inter : (A ∪ B) ∩ N = A := by
        ext w
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hwA | hwB, hwN⟩
          · exact hwA
          · exact absurd hwN (Finset.mem_sdiff.mp (hBUN hwB)).2
        · intro hwA; exact ⟨Or.inl hwA, hAN hwA⟩
      have hAB_sdiff : (A ∪ B) \ N = B := by
        ext w
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hwA | hwB, hwN⟩
          · exact absurd (hAN hwA) hwN
          · exact hwB
        · intro hwB; exact ⟨Or.inr hwB, (Finset.mem_sdiff.mp (hBUN hwB)).2⟩
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine ⟨A ∪ B, ?_, Prod.ext hAB_inter hAB_sdiff⟩
      simp only [mem_filter, mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hAN.trans hNU) (hBUN.trans Finset.sdiff_subset), ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
      · rw [hAB_inter, hAc]
  rw [hfib, hNcard, hMcard]
  push_cast
  ring

/-- `Ψ_{K_{1,r}}(H)` depends ONLY on the degree sequence `H.degree` for every `r ≥ 1`. -/
theorem psiStar_eq_of_degree_eq (p : ℝ) {H₁ H₂ : SimpleGraph V}
    (hdeg : ∀ v : V, H₁.degree v = H₂.degree v) (r : ℕ) :
    psiStar p H₁ r = psiStar p H₂ r := by
  unfold psiStar
  apply Finset.sum_congr rfl
  intro v _
  rw [starElemSym_eq_krawtchouk, starElemSym_eq_krawtchouk, hdeg v]

/-- Exact relation `Ψ_{K_{1,1}}(H) = 2 Ψ_{K_2}(H)`. -/
theorem psiStar_one_eq_two_psiK2 (p : ℝ) (H : SimpleGraph V) :
    psiStar p H 1 = 2 * psiK2 p H := by
  unfold psiStar starElemSym psiK2
  have h1 : ∑ v : V, ∑ S ∈ (Finset.univ.erase v).powersetCard 1, ∏ w ∈ S, chiEdge p H v w =
      ∑ v : V, ∑ w ∈ Finset.univ.erase v, chiEdge p H v w := by
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp
  rw [h1]
  have hord : ∑ v : V, ∑ w ∈ Finset.univ.erase v, chiEdge p H v w =
      ∑ x ∈ (Finset.univ : Finset (V × V)).filter (fun x => x.1 ≠ x.2),
        chiSym2 p H s(x.1, x.2) := by
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun w : V => v ≠ w)) = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro w _
    exact (chiSym2_mk p H v w).symm
  rw [hord]
  have hfib :
      ∑ x ∈ (Finset.univ : Finset (V × V)).filter (fun x => x.1 ≠ x.2),
        chiSym2 p H s(x.1, x.2) =
      ∑ e ∈ offDiagSym2 V,
        ∑ _x ∈ ((Finset.univ : Finset (V × V)).filter (fun x => x.1 ≠ x.2)).filter
          (fun x => s(x.1, x.2) = e), chiSym2 p H e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : V × V => s(x.1, x.2)) (t := offDiagSym2 V)]
    · apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, offDiagSym2, Sym2.mk_isDiag_iff] at hx ⊢
      exact hx
  rw [hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := by
      simp only [offDiagSym2, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff] at he
      exact he
    have hset :
        ((Finset.univ : Finset (V × V)).filter (fun x => x.1 ≠ x.2)).filter
          (fun x => s(x.1, x.2) = s(u, w)) = {(u, w), (w, u)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
        Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huw, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huw.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.sum_pair (by intro h; exact huw (congrArg Prod.fst h))]
    ring

/-- `Ψ_{K_2}(H)` depends ONLY on the degree sequence `H.degree`. -/
theorem psiK2_eq_of_degree_eq (p : ℝ) {H₁ H₂ : SimpleGraph V}
    (hdeg : ∀ v : V, H₁.degree v = H₂.degree v) :
    psiK2 p H₁ = psiK2 p H₂ := by
  have h := psiStar_eq_of_degree_eq p hdeg 1
  rw [psiStar_one_eq_two_psiK2, psiStar_one_eq_two_psiK2] at h
  linarith

/-- **Exact square-expansion identity (`Proposition 2`):**
`Ψ_{K_2}(H)² = ∑_{e ∈ E(K_n)} χ_e(H)² + 2 Ψ_{K_{1,2}}(H) + 2 Ψ_{2K_2}(H)`. -/
theorem psiK2_sq_eq (p : ℝ) (H : SimpleGraph V) :
    (psiK2 p H) ^ 2 =
      (∑ e ∈ offDiagSym2 V, (chiSym2 p H e) ^ 2) +
      2 * psiStar p H 2 +
      2 * psi2K2 p H := by
  unfold psiK2 psi2K2
  rw [sq, Finset.sum_mul]
  have hsplit :
      ∑ e₁ ∈ offDiagSym2 V, chiSym2 p H e₁ * ∑ e₂ ∈ offDiagSym2 V, chiSym2 p H e₂ =
      (∑ e ∈ offDiagSym2 V, (chiSym2 p H e) ^ 2) +
      (∑ e₁ ∈ offDiagSym2 V,
        ∑ e₂ ∈ (offDiagSym2 V).filter (fun e₂ => e₂ ≠ e₁ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂),
          chiSym2 p H e₁ * chiSym2 p H e₂) +
      (∑ e₁ ∈ offDiagSym2 V,
        ∑ e₂ ∈ (offDiagSym2 V).filter (fun e₂ => ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)),
          chiSym2 p H e₁ * chiSym2 p H e₂) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e₁ he₁
    rw [Finset.mul_sum]
    have hpart : offDiagSym2 V =
        {e₁} ∪
        ((offDiagSym2 V).filter (fun e₂ => e₂ ≠ e₁ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)) ∪
        ((offDiagSym2 V).filter (fun e₂ => ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂))) := by
      ext e₂
      simp only [mem_union, mem_singleton, mem_filter]
      constructor
      · intro he₂
        by_cases heq : e₂ = e₁
        · exact Or.inl (Or.inl heq)
        · by_cases hsh : ∃ v : V, v ∈ e₁ ∧ v ∈ e₂
          · exact Or.inl (Or.inr ⟨he₂, heq, hsh⟩)
          · push Not at hsh
            exact Or.inr ⟨he₂, fun v hv => hsh v hv.1 hv.2⟩
      · rintro ((rfl | ⟨he₂, _, _⟩) | ⟨he₂, _⟩)
        · exact he₁
        · exact he₂
        · exact he₂
    have hd1 : Disjoint ({e₁} : Finset (Sym2 V))
        ((offDiagSym2 V).filter (fun e₂ => e₂ ≠ e₁ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)) := by
      simp
    have hd2 : Disjoint
        ({e₁} ∪ (offDiagSym2 V).filter (fun e₂ => e₂ ≠ e₁ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂))
        ((offDiagSym2 V).filter (fun e₂ => ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂))) := by
      rw [Finset.disjoint_left]
      intro e₂ hL hR
      simp only [mem_union, mem_singleton, mem_filter] at hL hR
      rcases hL with rfl | ⟨_, _, v, hv1, hv2⟩
      · induction e₂ using Sym2.ind with
        | _ a b => exact hR.2 a ⟨Sym2.mem_mk_left a b, Sym2.mem_mk_left a b⟩
      · exact hR.2 v ⟨hv1, hv2⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, sq]
  rw [hsplit]
  have hcherry :
      (∑ e₁ ∈ offDiagSym2 V,
        ∑ e₂ ∈ (offDiagSym2 V).filter (fun e₂ => e₂ ≠ e₁ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂),
          chiSym2 p H e₁ * chiSym2 p H e₂) =
      2 * psiStar p H 2 := by
    have hrhs : 2 * psiStar p H 2 =
        ∑ v : V, ∑ u ∈ Finset.univ.erase v, ∑ w ∈ (Finset.univ.erase v).erase u,
          chiEdge p H v u * chiEdge p H v w := by
      unfold psiStar starElemSym
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      set U := Finset.univ.erase v
      have hord :
          ∑ u ∈ U, ∑ w ∈ U.erase u, chiEdge p H v u * chiEdge p H v w =
          ∑ S ∈ U.powersetCard 2, 2 * ∏ x ∈ S, chiEdge p H v x := by
        have hpair :
            ∑ u ∈ U, ∑ w ∈ U.erase u, chiEdge p H v u * chiEdge p H v w =
            ∑ x ∈ (U ×ˢ U).filter (fun x => x.1 ≠ x.2), chiEdge p H v x.1 * chiEdge p H v x.2 := by
          rw [Finset.sum_filter, Finset.sum_product]
          apply Finset.sum_congr rfl
          intro u _
          rw [← Finset.sum_filter]
          have hf : U.filter (fun w => u ≠ w) = U.erase u := by
            ext w; simp only [mem_filter, mem_erase, ne_comm, and_comm]
          rw [hf]
        rw [hpair]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : V × V => ({x.1, x.2} : Finset V))
          (t := U.powersetCard 2)]
        · apply Finset.sum_congr rfl
          intro S hS
          obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
          subst hSab
          have haU : a ∈ U := (Finset.mem_powersetCard.mp hS).1 (by simp)
          have hbU : b ∈ U := (Finset.mem_powersetCard.mp hS).1 (by simp)
          have hfib : ((U ×ˢ U).filter (fun x => x.1 ≠ x.2)).filter
              (fun x : V × V => ({x.1, x.2} : Finset V) = {a, b}) = {(a, b), (b, a)} := by
            ext ⟨x, y⟩
            simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨⟨_, _⟩, hxy⟩, hset⟩
              have hx : x ∈ ({a, b} : Finset V) := by rw [← hset]; simp
              have hy : y ∈ ({a, b} : Finset V) := by rw [← hset]; simp
              simp only [mem_insert, mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact absurd rfl hxy
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hxy
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · rw [h1, h2]; exact ⟨⟨⟨haU, hbU⟩, hab⟩, rfl⟩
              · rw [h1, h2]; exact ⟨⟨⟨hbU, haU⟩, hab.symm⟩, Finset.pair_comm b a⟩
          rw [hfib, Finset.sum_pair (by intro h; exact hab (congrArg Prod.fst h)),
            Finset.prod_pair hab]
          ring
        · intro x hx
          simp only [mem_filter, mem_product, mem_powersetCard] at hx ⊢
          refine ⟨Finset.insert_subset_iff.mpr ⟨hx.1.1, Finset.singleton_subset_iff.mpr hx.1.2⟩,
            Finset.card_pair hx.2⟩
      rw [hord, ← Finset.mul_sum]
    rw [hrhs]
    let A : Finset (Sym2 V × Sym2 V) :=
      (offDiagSym2 V).sigma (fun e₁ =>
        (offDiagSym2 V).filter (fun e₂ => e₂ ≠ e₁ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂))
      |>.map ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
    let B : Finset (V × V × V) :=
      (Finset.univ : Finset (V × V × V)).filter
        (fun t => t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1)
    have hL :
        (∑ e₁ ∈ offDiagSym2 V,
          ∑ e₂ ∈ (offDiagSym2 V).filter (fun e₂ => e₂ ≠ e₁ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂),
            chiSym2 p H e₁ * chiSym2 p H e₂) =
        ∑ x ∈ A, chiSym2 p H x.1 * chiSym2 p H x.2 := by
      dsimp only [A]
      rw [Finset.sum_map, Finset.sum_sigma]
      rfl
    have hR :
        (∑ v : V, ∑ u ∈ Finset.univ.erase v, ∑ w ∈ (Finset.univ.erase v).erase u,
          chiEdge p H v u * chiEdge p H v w) =
        ∑ t ∈ B, chiEdge p H t.1 t.2.1 * chiEdge p H t.1 t.2.2 := by
      simp only [B, Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro v _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
      have h0 : ∑ x : V, (if v ≠ v ∧ x ≠ v ∧ x ≠ v then chiEdge p H v v * chiEdge p H v x else 0) = 0 := by
        simp
      rw [h0, add_zero]
      apply Finset.sum_congr rfl; intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun w : V => u ≠ v ∧ w ≠ v ∧ w ≠ u)) =
          (Finset.univ.erase v).erase u := by
        ext w; simp [huv, and_comm]
      rw [hf]
    rw [hL, hR]
    refine (Finset.sum_bij (fun (t : V × V × V) _ => (s(t.1, t.2.1), s(t.1, t.2.2))) ?_ ?_ ?_ ?_).symm
    · intro ⟨v, u, w⟩ ht
      simp only [B, mem_filter, mem_univ, true_and] at ht
      rcases ht with ⟨huv, hwv, hwu⟩
      simp only [A, mem_map, mem_sigma, mem_filter, offDiagSym2, mem_univ, true_and]
      refine ⟨⟨s(v, u), s(v, w)⟩, ⟨by simp [huv.symm], by simp [hwv.symm], ?_,
        ⟨v, Sym2.mem_mk_left v u, Sym2.mem_mk_left v w⟩⟩, rfl⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    · intro ⟨v₁, u₁, w₁⟩ ht₁ ⟨v₂, u₂, w₂⟩ ht₂ heq
      simp only [B, mem_filter, mem_univ, true_and] at ht₁ ht₂
      simp only [Prod.mk.injEq, Sym2.eq_iff] at heq
      rcases heq with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> simp_all
    · rintro ⟨e₁, e₂⟩ hmem
      simp only [A, mem_map, mem_sigma, mem_filter, offDiagSym2, mem_univ, true_and] at hmem
      rcases hmem with ⟨⟨e₁', e₂'⟩, ⟨hd1, hd2, hne, v, hv1, hv2⟩, heq⟩
      have heq1 : e₁' = e₁ := congrArg Prod.fst heq
      have heq2 : e₂' = e₂ := congrArg Prod.snd heq
      subst heq1 heq2
      obtain ⟨u, he1⟩ := Sym2.mem_iff_exists.mp hv1
      obtain ⟨w, he2⟩ := Sym2.mem_iff_exists.mp hv2
      subst he1; subst he2
      have huv : u ≠ v := by
        intro h; subst h; exact hd1 (Sym2.mk_isDiag_iff.mpr rfl)
      have hwv : w ≠ v := by
        intro h; subst h; exact hd2 (Sym2.mk_isDiag_iff.mpr rfl)
      have hwu : w ≠ u := by
        intro h; subst h; exact hne rfl
      exact ⟨(v, u, w), by simp [B, huv, hwv, hwu], rfl⟩
    · intro ⟨v, u, w⟩ _
      rw [chiSym2_mk, chiSym2_mk]
  rw [hcherry]
  ring

/-- `∑_e χ_e(H)²` depends ONLY on the edge count, hence ONLY on the degree sequence `H.degree`. -/
theorem sum_chiSym2_sq_eq_of_degree_eq (p : ℝ) {H₁ H₂ : SimpleGraph V}
    (hdeg : ∀ v : V, H₁.degree v = H₂.degree v) :
    (∑ e ∈ offDiagSym2 V, (chiSym2 p H₁ e) ^ 2) =
      (∑ e ∈ offDiagSym2 V, (chiSym2 p H₂ e) ^ 2) := by
  have hedge : ∀ H : SimpleGraph V,
      (∑ e ∈ offDiagSym2 V, (chiSym2 p H e) ^ 2) =
      (H.edgeFinset.card : ℝ) * (walshEdgeVal p) ^ 2 +
        ((offDiagSym2 V).card - H.edgeFinset.card : ℕ) * (walshNonEdgeVal p) ^ 2 := by
    intro H
    have hsub : H.edgeFinset ⊆ offDiagSym2 V := by
      intro e he
      simp only [offDiagSym2, mem_filter, mem_univ, true_and]
      exact H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
    have hpart : offDiagSym2 V = H.edgeFinset ∪ (offDiagSym2 V \ H.edgeFinset) :=
      (Finset.union_sdiff_of_subset hsub).symm
    conv_lhs => rw [hpart]
    rw [Finset.sum_union Finset.disjoint_sdiff]
    have h1 : ∑ e ∈ H.edgeFinset, (chiSym2 p H e) ^ 2 =
        (H.edgeFinset.card : ℝ) * (walshEdgeVal p) ^ 2 := by
      have : ∀ e ∈ H.edgeFinset, (chiSym2 p H e) ^ 2 = (walshEdgeVal p) ^ 2 := by
        intro e he; simp [chiSym2, SimpleGraph.mem_edgeFinset.mp he]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ e ∈ offDiagSym2 V \ H.edgeFinset, (chiSym2 p H e) ^ 2 =
        ((offDiagSym2 V).card - H.edgeFinset.card : ℕ) * (walshNonEdgeVal p) ^ 2 := by
      have : ∀ e ∈ offDiagSym2 V \ H.edgeFinset, (chiSym2 p H e) ^ 2 = (walshNonEdgeVal p) ^ 2 := by
        intro e he
        have hnot : e ∉ H.edgeSet := fun hm => (Finset.mem_sdiff.mp he).2 (SimpleGraph.mem_edgeFinset.mpr hm)
        simp [chiSym2, hnot]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub]
    rw [h1, h2]
  have hcards : H₁.edgeFinset.card = H₂.edgeFinset.card := by
    have h1 := H₁.sum_degrees_eq_twice_card_edges
    have h2 := H₂.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, H₁.degree v = ∑ v : V, H₂.degree v :=
      Finset.sum_congr rfl (fun v _ => hdeg v)
    omega
  rw [hedge H₁, hedge H₂, hcards]

/-- **Proposition 2 (`2K₂` Degree-Sequence Measurability):**
`Ψ_{2K_2}(H)` depends ONLY on the degree sequence `H.degree`. -/
theorem psi2K2_eq_of_degree_eq (p : ℝ) {H₁ H₂ : SimpleGraph V}
    (hdeg : ∀ v : V, H₁.degree v = H₂.degree v) :
    psi2K2 p H₁ = psi2K2 p H₂ := by
  have hsq1 := psiK2_sq_eq p H₁
  have hsq2 := psiK2_sq_eq p H₂
  have hk2 := psiK2_eq_of_degree_eq p hdeg
  have hch := psiStar_eq_of_degree_eq p hdeg 2
  have hsum := sum_chiSym2_sq_eq_of_degree_eq p hdeg
  have hsq_eq : (psiK2 p H₁) ^ 2 = (psiK2 p H₂) ^ 2 := by rw [hk2]
  linarith

/-- `G(n, p)` probability mass of a finite `SimpleGraph V`. -/
noncomputable def gnpProb (p : ℝ) (H : SimpleGraph V) : ℝ :=
  p ^ H.edgeFinset.card * (1 - p) ^ ((offDiagSym2 V).card - H.edgeFinset.card)

/-- Exact degree-sequence map `H ↦ (fun v => H.degree v)` (using classical decidability). -/
noncomputable def degFun (H : SimpleGraph V) : V → ℕ := fun v => H.degree v

/-- Exact conditional expectation `E[X | D]` under `G(n, p)`. -/
noncomputable def condExpDeg (p : ℝ) (X : SimpleGraph V → ℝ) (H : SimpleGraph V) : ℝ :=
  (∑ H' ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun H' => degFun H' = degFun H),
      gnpProb p H' * X H') /
  (∑ H' ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun H' => degFun H' = degFun H),
      gnpProb p H')

/-- **Proposition 2 (Exact Orthogonality of `X - E[X | D]` to Every Degree-Measurable Function):**
In `L²(G(n, p))`, `X - E[X | D]` is strictly orthogonal to every degree-sequence measurable
function `f`, and hence has **zero Walsh weight** on `K_2`, every star `K_{1,r}` (`r ≥ 1`),
and `2K_2`. -/
theorem orthogonal_to_degMeasurable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (X f : SimpleGraph V → ℝ)
    (hf : ∀ H₁ H₂ : SimpleGraph V, (∀ v : V, H₁.degree v = H₂.degree v) → f H₁ = f H₂) :
    ∑ H : SimpleGraph V, gnpProb p H * (X H - condExpDeg p X H) * f H = 0 := by
  let degs : Finset (V → ℕ) := Finset.univ.image (fun H : SimpleGraph V => degFun H)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun H : SimpleGraph V => degFun H) (t := degs)]
  · apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨H₀, _, rfl⟩ := Finset.mem_image.mp hd
    set fib := (Finset.univ : Finset (SimpleGraph V)).filter (fun H' => degFun H' = degFun H₀)
    have hZpos : 0 < ∑ H' ∈ fib, gnpProb p H' := by
      have hH₀ : H₀ ∈ fib := by simp [fib]
      have hpos : 0 < gnpProb p H₀ :=
        mul_pos (pow_pos hp0 _) (pow_pos (by linarith) _)
      exact Finset.sum_pos' (fun H' _ => mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _))
        ⟨H₀, hH₀, hpos⟩
    have hf_const : ∀ H ∈ fib, f H = f H₀ := by
      intro H hH
      exact hf H H₀ (fun v => congrFun (Finset.mem_filter.mp hH).2 v)
    have hce_const : ∀ H ∈ fib, condExpDeg p X H =
        (∑ H' ∈ fib, gnpProb p H' * X H') / (∑ H' ∈ fib, gnpProb p H') := by
      intro H hH
      unfold condExpDeg
      rw [(Finset.mem_filter.mp hH).2]
    calc ∑ H ∈ fib, gnpProb p H * (X H - condExpDeg p X H) * f H
        = ∑ H ∈ fib, (gnpProb p H * X H -
            gnpProb p H * ((∑ H' ∈ fib, gnpProb p H' * X H') / (∑ H' ∈ fib, gnpProb p H'))) * f H₀ := by
          apply Finset.sum_congr rfl
          intro H hH
          rw [hf_const H hH, hce_const H hH]
          ring
      _ = ((∑ H ∈ fib, gnpProb p H * X H) -
            (∑ H ∈ fib, gnpProb p H) * ((∑ H' ∈ fib, gnpProb p H' * X H') / (∑ H' ∈ fib, gnpProb p H'))) * f H₀ := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by
          rw [mul_div_cancel₀ _ (ne_of_gt hZpos), sub_self, zero_mul]
  · intro H _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ H)

/-- Corollary of Proposition 2: `X - E[X | D]` has zero Walsh weight on `K_2`, `K_{1,r}`, and `2K_2`. -/
theorem walsh_star_and_2K2_annihilation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (X : SimpleGraph V → ℝ) :
    (∑ H : SimpleGraph V, gnpProb p H * (X H - condExpDeg p X H) * psiK2 p H = 0) ∧
    (∀ r : ℕ, ∑ H : SimpleGraph V, gnpProb p H * (X H - condExpDeg p X H) * psiStar p H r = 0) ∧
    (∑ H : SimpleGraph V, gnpProb p H * (X H - condExpDeg p X H) * psi2K2 p H = 0) :=
  ⟨orthogonal_to_degMeasurable hp0 hp1 X (psiK2 p) (fun _ _ h => psiK2_eq_of_degree_eq p h),
   fun r => orthogonal_to_degMeasurable hp0 hp1 X (fun H => psiStar p H r)
     (fun _ _ h => psiStar_eq_of_degree_eq p h r),
   orthogonal_to_degMeasurable hp0 hp1 X (psi2K2 p) (fun _ _ h => psi2K2_eq_of_degree_eq p h)⟩

end WalshBasis

/-! ### Proposition 3: Regular-Graph `P₄`/`C₃` Identity & Tree Homomorphism Theorem -/

section RegularGraphTrees

/-- Number of labelled injective `P₄` homomorphisms `(a, b, c, d)` into `G`.
Equals `2 * N_{P₄}(G)` (each unlabelled `P₄` has 2 orientations). -/
noncomputable def injP4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset (V × V × V × V)).filter (fun t =>
    let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
    a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d)).card

/-- Number of labelled injective `C₃` homomorphisms `(a, b, c)` into `G`.
Equals `6 * N_{C₃}(G)` (each unlabelled triangle has 6 labelings). -/
noncomputable def injC3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset (V × V × V)).filter (fun t =>
    let a := t.1; let b := t.2.1; let c := t.2.2
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)).card

/-- Unlabelled `P₄` Walsh sum `Ψ_{P₄}(H) = (1/2) ∑_{(a,b,c,d) distinct} χ_{ab} χ_{bc} χ_{cd}`. -/
noncomputable def psiP4 {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ) (H : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ (Finset.univ : Finset (V × V × V × V)).filter (fun t =>
    let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d),
    chiEdge p H t.1 t.2.1 * chiEdge p H t.2.1 t.2.2.1 * chiEdge p H t.2.2.1 t.2.2.2

/-- **Proposition 3 (`P₄` Cycle-Determination in Regular Graphs):**
For every `d`-regular finite `SimpleGraph V`,
`injP4 G + injC3 G = |V| * d * (d - 1)²`
(equivalently `2 N_{P₄}(G) + 6 N_{C₃}(G) = n d (d - 1)²`). -/
theorem regular_injP4_add_injC3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    injP4 G + injC3 G = Fintype.card V * d * (d - 1) ^ 2 := by
  set W : Finset (V × V × V × V) :=
    (Finset.univ : Finset (V × V × V × V)).filter (fun t =>
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧ G.Adj t.2.2.1 t.2.2.2 ∧
      t.1 ≠ t.2.2.1 ∧ t.2.2.2 ≠ t.2.1)
  have hWcard : W.card = Fintype.card V * d * (d - 1) ^ 2 := by
    have h1 : W.card = ∑ b : V, ∑ a ∈ G.neighborFinset b,
        ∑ c ∈ (G.neighborFinset b).erase a, ((G.neighborFinset c).erase b).card := by
      have hsum_eq :
          (∑ b : V, ∑ a ∈ G.neighborFinset b, ∑ c ∈ (G.neighborFinset b).erase a,
            ∑ _x ∈ (G.neighborFinset c).erase b, (1 : ℕ)) =
          ∑ t : V × V × V × V, if t ∈ W then 1 else 0 := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have ha : ∀ f : V → ℕ, ∑ a ∈ G.neighborFinset b, f a =
            ∑ a : V, if G.Adj a b then f a else 0 := by
          intro f
          rw [← Finset.sum_filter]
          congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
        rw [ha]
        apply Finset.sum_congr rfl; intro a _
        split_ifs with hab
        · have hc : ∀ g : V → ℕ, ∑ c ∈ (G.neighborFinset b).erase a, g c =
              ∑ c : V, if G.Adj b c ∧ a ≠ c then g c else 0 := by
            intro g
            rw [← Finset.sum_filter]
            congr 1; ext c; simp [SimpleGraph.mem_neighborFinset, ne_comm, and_comm]
          rw [hc]
          apply Finset.sum_congr rfl; intro c _
          split_ifs with hbc
          · have hx : (Finset.univ.filter (fun x : V => (a, b, c, x) ∈ W)) =
                (G.neighborFinset c).erase b := by
              ext x
              simp [W, hab, hbc.1, hbc.2, SimpleGraph.mem_neighborFinset, and_comm]
            rw [← hx, Finset.sum_filter]
          · symm
            apply Finset.sum_eq_zero; intro x _
            have hnot : (a, b, c, x) ∉ W := by
              simp only [W, mem_filter, mem_univ, true_and]
              intro h; exact hbc ⟨h.2.1, h.2.2.2.1⟩
            simp [hnot]
        · symm
          apply Finset.sum_eq_zero; intro c _
          apply Finset.sum_eq_zero; intro x _
          have hnot : (a, b, c, x) ∉ W := by
            simp only [W, mem_filter, mem_univ, true_and]
            intro h; exact hab h.1
          simp [hnot]
      have hcard_W : (∑ t : V × V × V × V, if t ∈ W then (1 : ℕ) else 0) = W.card := by
        simp
      simpa [hcard_W] using hsum_eq.symm
    rw [h1]
    have hdeg : ∀ v : V, (G.neighborFinset v).card = d := fun v => by
      rw [G.card_neighborFinset_eq_degree, hreg v]
    have hinner : ∀ b : V, ∀ a ∈ G.neighborFinset b, ∀ c ∈ (G.neighborFinset b).erase a,
        ((G.neighborFinset c).erase b).card = d - 1 := by
      intro b a _ c hc
      have hbc : b ∈ G.neighborFinset c :=
        (SimpleGraph.mem_neighborFinset G c b).mpr
          ((SimpleGraph.mem_neighborFinset G b c).mp (Finset.mem_of_mem_erase hc)).symm
      rw [Finset.card_erase_of_mem hbc, hdeg c]
    calc ∑ b : V, ∑ a ∈ G.neighborFinset b, ∑ c ∈ (G.neighborFinset b).erase a,
          ((G.neighborFinset c).erase b).card
        = ∑ b : V, ∑ a ∈ G.neighborFinset b, ∑ _c ∈ (G.neighborFinset b).erase a, (d - 1) := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro a ha
          exact Finset.sum_congr rfl (fun c hc => hinner b a ha c hc)
      _ = ∑ b : V, ∑ a ∈ G.neighborFinset b, (d - 1) * (d - 1) := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro a ha
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha, hdeg b]
      _ = ∑ _b : V, d * ((d - 1) * (d - 1)) := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_const, smul_eq_mul, hdeg b]
      _ = Fintype.card V * d * (d - 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hpart : (W.filter (fun t => t.1 ≠ t.2.2.2)).card +
      (W.filter (fun t => t.1 = t.2.2.2)).card = W.card := by
    have h := Finset.card_filter_add_card_filter_not (s := W) (p := fun t => t.1 ≠ t.2.2.2)
    simpa [not_ne_iff] using h
  have hP4 : (W.filter (fun t => t.1 ≠ t.2.2.2)).card = injP4 G := by
    unfold injP4
    congr 1; ext ⟨a, b, c, x⟩
    simp only [W, mem_filter, mem_univ, true_and]
    tauto
  have hC3 : (W.filter (fun t => t.1 = t.2.2.2)).card = injC3 G := by
    unfold injC3
    refine Finset.card_bij (fun t _ => (t.1, t.2.1, t.2.2.1)) ?_ ?_ ?_
    · rintro ⟨a, b, c, x⟩ ht
      simp only [W, mem_filter, mem_univ, true_and] at ht ⊢
      rcases ht with ⟨⟨hab, hbc, hcx, _, _⟩, rfl⟩
      exact ⟨hab, hbc, hcx⟩
    · rintro ⟨a₁, b₁, c₁, x₁⟩ ht₁ ⟨a₂, b₂, c₂, x₂⟩ ht₂ heq
      simp only [W, mem_filter, mem_univ, true_and] at ht₁ ht₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      have hx : x₁ = x₂ := ht₁.2.symm.trans ht₂.2
      subst hx; rfl
    · rintro ⟨a, b, c⟩ ht
      simp only [mem_filter, mem_univ, true_and] at ht
      rcases ht with ⟨hab, hbc, hca⟩
      refine ⟨(a, b, c, a), ?_, rfl⟩
      simp [W, hab, hbc, hca, G.ne_of_adj hca.symm, G.ne_of_adj hab]
  omega

/-- Every finite tree with at least 2 vertices has a leaf (vertex of degree 1). -/
lemma isTree_exists_leaf {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) :
    ∃ u : W, T.degree u = 1 := by
  have hconn : T.Connected := hT.connected
  have hpos : ∀ v : W, 1 ≤ T.degree v := by
    intro v
    have hex : ∃ w : W, w ≠ v := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card W ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
      omega
    obtain ⟨w, hw⟩ := hex
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons hadj _ =>
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset T v _).mpr hadj⟩
  have hedge : T.edgeFinset.card + 1 = Fintype.card W := by
    have h := hT.card_edgeFinset
    omega
  have hsum : ∑ v : W, T.degree v = 2 * (Fintype.card W - 1) := by
    rw [T.sum_degrees_eq_twice_card_edges]
    omega
  by_contra hno
  push Not at hno
  have hge2 : ∀ v : W, 2 ≤ T.degree v := fun v => by
    have h1 := hpos v; have hne := hno v; omega
  have hlb : 2 * Fintype.card W ≤ ∑ v : W, T.degree v := by
    calc 2 * Fintype.card W
        = ∑ _v : W, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : W, T.degree v := Finset.sum_le_sum (fun v _ => hge2 v)
  omega

/-- Deleting a leaf `u` from a tree `T` leaves a tree on `{w // w ≠ u}`. -/
lemma isTree_induce_ne_leaf {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {u : W} (hdeg : T.degree u = 1) :
    (T.induce {w : W | w ≠ u}).IsTree := by
  set S : Set W := {w : W | w ≠ u}
  have hacyc : (T.induce S).IsAcyclic := by
    intro ⟨a, ha⟩ p hp
    exact hT.isAcyclic (p.map (SimpleGraph.Embedding.induce (G := T) S).toHom)
      (hp.map (SimpleGraph.Embedding.induce (G := T) S).injective)
  have hne : Nonempty S := by
    have hc1 : (T.neighborFinset u).card = 1 := by rwa [T.card_neighborFinset_eq_degree]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
    have huv : T.Adj u v := (SimpleGraph.mem_neighborFinset T u v).mp (by rw [hv]; simp)
    exact ⟨⟨v, (T.ne_of_adj huv).symm⟩⟩
  have hpre : (T.induce S).Preconnected := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨p⟩ := hT.connected.preconnected a b
    let q := p.bypass
    have hq_path : q.IsPath := p.bypass_isPath
    have hu_not : u ∉ q.support := by
      intro hu
      have hua : u ≠ a := Ne.symm ha
      have hub : u ≠ b := Ne.symm hb
      have hdeg2 : 2 ≤ T.degree u := by
        let q₁ := q.takeUntil u hu
        let q₂ := q.dropUntil u hu
        have hq₁_ne : ¬ q₁.Nil := by
          intro hnil
          exact hua (SimpleGraph.Walk.Nil.eq hnil).symm
        have hq₂_ne : ¬ q₂.Nil := by
          intro hnil
          exact hub (SimpleGraph.Walk.Nil.eq hnil)
        let r₁ := q₁.reverse
        have hr₁_ne : ¬ r₁.Nil := by simpa [r₁] using hq₁_ne
        let v₁ := r₁.snd
        let v₂ := q₂.snd
        have hv₁ : T.Adj u v₁ := r₁.adj_snd hr₁_ne
        have hv₂ : T.Adj u v₂ := q₂.adj_snd hq₂_ne
        have hv12 : v₁ ≠ v₂ := by
          intro heq
          have hcat : q₁.append q₂ = q := SimpleGraph.Walk.take_spec q hu
          have hnodup : q.support.Nodup := hq_path.support_nodup
          rw [← hcat, SimpleGraph.Walk.support_append] at hnodup
          have hv1_mem : v₁ ∈ q₁.support.dropLast := by
            cases hr : r₁ with
            | nil => exact absurd (by rw [hr]; exact SimpleGraph.Walk.Nil.nil) hr₁_ne
            | @cons _ w _ hadj rest =>
              have hw : v₁ = w := by simp [v₁, hr]
              subst hw
              have hrev : q₁ = (SimpleGraph.Walk.cons hadj rest).reverse := by
                have := congrArg SimpleGraph.Walk.reverse hr
                simpa [r₁] using this
              rw [hrev, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons]
              rw [List.reverse_cons, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
              simp [SimpleGraph.Walk.start_mem_support]
          have hv2_mem : v₂ ∈ q₂.support.tail := by
            cases hq2 : q₂ with
            | nil => exact absurd (by rw [hq2]; exact SimpleGraph.Walk.Nil.nil) hq₂_ne
            | @cons _ w _ hadj rest =>
              have hw : v₂ = w := by simp [v₂, hq2]
              subst hw
              rw [SimpleGraph.Walk.support_cons]
              simp [SimpleGraph.Walk.start_mem_support]
          have hsupp_eq : q₁.support ++ q₂.support.tail =
              q₁.support.dropLast ++ (u :: q₂.support.tail) := by
            have hne_q1 : q₁.support ≠ [] := SimpleGraph.Walk.support_ne_nil q₁
            have hlast : q₁.support.getLast hne_q1 = u := SimpleGraph.Walk.getLast_support q₁
            conv_lhs => rw [← List.dropLast_append_getLast hne_q1, hlast, List.append_assoc]
            rfl
          rw [hsupp_eq, List.nodup_append] at hnodup
          exact hnodup.2.2 v₁ hv1_mem v₂ (List.mem_cons_of_mem u hv2_mem) heq
        have hsub : ({v₁, v₂} : Finset W) ⊆ T.neighborFinset u := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset T u v₁).mpr hv₁
          · exact (SimpleGraph.mem_neighborFinset T u v₂).mpr hv₂
        rw [← T.card_neighborFinset_eq_degree]
        calc 2 = ({v₁, v₂} : Finset W).card := (Finset.card_pair hv12).symm
          _ ≤ (T.neighborFinset u).card := Finset.card_le_card hsub
      omega
    exact ⟨q.induce S (fun x hx => by intro hxu; exact hu_not (hxu ▸ hx))⟩
  exact ⟨⟨hpre⟩, hacyc⟩

/-- **Proposition 3 (Exact Regular-Graph Tree Homomorphism Count):**
For every finite tree `T : SimpleGraph W` (`T.IsTree`) and every `d`-regular finite
`SimpleGraph V`,
`Fintype.card (T →g G) = Fintype.card V * d ^ (Fintype.card W - 1)`. -/
theorem hom_tree_regular {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (T : SimpleGraph W) (hT : T.IsTree) :
    Fintype.card (T →g G) = Fintype.card V * d ^ (Fintype.card W - 1) := by
  suffices h : ∀ n : ℕ, ∀ (W : Type _) [Fintype W] [DecidableEq W] (T : SimpleGraph W),
      Fintype.card W = n → T.IsTree →
      Fintype.card (T →g G) = Fintype.card V * d ^ (n - 1) by
    exact h (Fintype.card W) W T rfl hT
  intro n
  induction n with
  | zero =>
    intro W _ _ T hcard hT
    have : Nonempty W := hT.connected.nonempty
    exact absurd hcard (ne_of_gt Fintype.card_pos)
  | succ m ih =>
    intro W _ _ T hcard hT
    cases m with
    | zero =>
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨w0⟩ := hT.connected.nonempty
      have heq : (T →g G) ≃ V :=
        { toFun := fun f => f w0
          invFun := fun v =>
            { toFun := fun _ => v
              map_rel' := fun {a b} hab => by
                have : a = b := Subsingleton.elim a b
                exact absurd this (T.ne_of_adj hab) }
          left_inv := fun f => by
            ext w
            change f w0 = f w
            rw [Subsingleton.elim w w0]
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq]
      simp
    | succ m' =>
      obtain ⟨u, hdeg⟩ := isTree_exists_leaf hT (by omega)
      have hc1 : (T.neighborFinset u).card = 1 := by rwa [T.card_neighborFinset_eq_degree]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
      have huv : T.Adj u v := (SimpleGraph.mem_neighborFinset T u v).mp (by rw [hv]; simp)
      have hv_uniq : ∀ w : W, T.Adj u w → w = v := by
        intro w hw
        have : w ∈ ({v} : Finset W) := by rw [← hv]; exact (SimpleGraph.mem_neighborFinset T u w).mpr hw
        exact Finset.mem_singleton.mp this
      set S : Set W := {w : W | w ≠ u}
      set T' := T.induce S
      have hT' : T'.IsTree := isTree_induce_ne_leaf hT hdeg
      have hcardS : Fintype.card S = m' + 1 := by
        have h1 : Fintype.card {w : W // w ≠ u} = (Finset.univ.erase u).card := by
          rw [Fintype.card_subtype]
          congr 1; ext w; simp
        change Fintype.card {w : W // w ≠ u} = m' + 1
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
        omega
      have hvS : v ∈ S := (T.ne_of_adj huv).symm
      let toF : (T →g G) → Σ f' : (T' →g G), {x : V // G.Adj (f' ⟨v, hvS⟩) x} :=
        fun f => ⟨f.comp (SimpleGraph.Embedding.induce (G := T) S).toHom, ⟨f u, f.map_rel huv.symm⟩⟩
      let invF : (Σ f' : (T' →g G), {x : V // G.Adj (f' ⟨v, hvS⟩) x}) → (T →g G) :=
        fun ⟨f', ⟨x, hx⟩⟩ =>
          { toFun := fun w => if hw : w = u then x else f' ⟨w, hw⟩
            map_rel' := by
              intro a b hab
              by_cases ha : a = u
              · subst ha
                have hb : b = v := hv_uniq b hab
                subst hb
                have hne : b ≠ a := hvS
                simp only [↓reduceDIte, hne]
                exact hx.symm
              · by_cases hb : b = u
                · subst hb
                  have ha' : a = v := hv_uniq a hab.symm
                  subst ha'
                  have hne : a ≠ b := hvS
                  simp only [hne, ↓reduceDIte]
                  exact hx
                · simp only [ha, hb, ↓reduceDIte]
                  exact f'.map_rel hab }
      have heq : (T →g G) ≃ Σ f' : (T' →g G), {x : V // G.Adj (f' ⟨v, hvS⟩) x} :=
        { toFun := toF
          invFun := invF
          left_inv := fun f => by
            ext w
            change (if hw : w = u then f u else f w) = f w
            by_cases hw : w = u <;> simp [hw]
          right_inv := fun ⟨f', ⟨x, hx⟩⟩ => by
            have hf' : (toF (invF ⟨f', ⟨x, hx⟩⟩)).1 = f' := by
              ext ⟨w, hw⟩
              have hwu : w ≠ u := hw
              change (if h : w = u then x else f' ⟨w, h⟩) = f' ⟨w, hw⟩
              simp [hwu]
            refine Sigma.ext hf' ?_
            exact (Subtype.heq_iff_coe_eq (fun _ => by rw [hf'])).mpr (by
              change (if h : u = u then x else _) = x; simp) }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      have hfib : ∀ f' : (T' →g G), Fintype.card {x : V // G.Adj (f' ⟨v, hvS⟩) x} = d := by
        intro f'
        rw [Fintype.card_subtype]
        have hf : (Finset.univ.filter (fun x : V => G.Adj (f' ⟨v, hvS⟩) x)) =
            G.neighborFinset (f' ⟨v, hvS⟩) := by
          ext x; simp [SimpleGraph.mem_neighborFinset]
        rw [hf, G.card_neighborFinset_eq_degree, hreg (f' ⟨v, hvS⟩)]
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hih := ih S T' hcardS hT'
      have hcard_eq : Fintype.card (T' →g G) = Fintype.card V * d ^ m' := by
        have h1 : m' + 1 - 1 = m' := by omega
        rw [h1] at hih
        exact (Fintype.card_congr (Equiv.refl _)).trans hih
      rw [hcard_eq]
      simp [pow_succ]
      ring

end RegularGraphTrees

/-! ### Explicit `P₄` Non-Measurability Witness (`C₆` vs `2C₃` on `Fin 6`) -/

section P4Witness

/-- The 6-cycle `C₆` on `Fin 6`: `0-1-2-3-4-5-0`. -/
def graphC6 : SimpleGraph (Fin 6) where
  Adj u v := (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases u with ⟨u, hu⟩; rcases h with h | h <;> omega⟩

/-- Disjoint union of two triangles `2C₃` on `Fin 6`: `{0,1,2}` and `{3,4,5}`. -/
def graph2C3 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val / 3 = v.val / 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **General `P₄` Walsh Difference Formula:**
For ANY finite vertex type `V`, ANY `p : ℝ`, and ANY two simple graphs `H₁, H₂ : SimpleGraph V`
having the **same degree sequence** (`∀ v, H₁.degree v = H₂.degree v`), all 0-, 1-, and 2-edge
subconfigurations inside `P₄`-frames cancel identically, yielding the exact identity
`Ψ_{P₄}(H₁) - Ψ_{P₄}(H₂) = (1/2) (b - a)³ (injP4 H₁ - injP4 H₂)`. -/
theorem psiP4_sub_eq_of_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) {H₁ H₂ : SimpleGraph V}
    (hdeg : ∀ v : V, H₁.degree v = H₂.degree v) :
    psiP4 p H₁ - psiP4 p H₂ =
      (1 / 2 : ℝ) * (walshEdgeVal p - walshNonEdgeVal p) ^ 3 *
        ((injP4 H₁ : ℝ) - (injP4 H₂ : ℝ)) := by
  set b := walshEdgeVal p
  set a := walshNonEdgeVal p
  set Δ := b - a
  set dom := (Finset.univ : Finset (V × V × V × V)).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2)
  let ind : SimpleGraph V → V → V → ℝ := fun H u v => if H.Adj u v then 1 else 0
  have hchi : ∀ (H : SimpleGraph V) (u v : V), chiEdge p H u v = Δ * ind H u v + a := by
    intro H u v; unfold chiEdge; dsimp only [ind, Δ, b, a]; split_ifs <;> ring
  have hexpand : ∀ H : SimpleGraph V,
      psiP4 p H = (1 / 2 : ℝ) * (
        Δ ^ 3 * (∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1 * ind H t.2.2.1 t.2.2.2) +
        Δ ^ 2 * a * (
          (∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1) +
          (∑ t ∈ dom, ind H t.2.1 t.2.2.1 * ind H t.2.2.1 t.2.2.2) +
          (∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.2.1 t.2.2.2)) +
        Δ * a ^ 2 * (
          (∑ t ∈ dom, ind H t.1 t.2.1) +
          (∑ t ∈ dom, ind H t.2.1 t.2.2.1) +
          (∑ t ∈ dom, ind H t.2.2.1 t.2.2.2)) +
        a ^ 3 * (dom.card : ℝ)) := by
    intro H
    unfold psiP4
    congr 1
    have hpt : ∀ t ∈ dom,
        chiEdge p H t.1 t.2.1 * chiEdge p H t.2.1 t.2.2.1 * chiEdge p H t.2.2.1 t.2.2.2 =
        Δ ^ 3 * (ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1 * ind H t.2.2.1 t.2.2.2) +
        Δ ^ 2 * a * (ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1 +
          ind H t.2.1 t.2.2.1 * ind H t.2.2.1 t.2.2.2 +
          ind H t.1 t.2.1 * ind H t.2.2.1 t.2.2.2) +
        Δ * a ^ 2 * (ind H t.1 t.2.1 + ind H t.2.1 t.2.2.1 + ind H t.2.2.1 t.2.2.2) +
        a ^ 3 := by
      intro t _
      rw [hchi, hchi, hchi]; ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Helper 1: Top term equals `(injP4 H : ℝ)`
  have htop : ∀ H : SimpleGraph V,
      (∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1 * ind H t.2.2.1 t.2.2.2) = (injP4 H : ℝ) := by
    intro H
    have hpt : ∀ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1 * ind H t.2.2.1 t.2.2.2 =
        if (H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2.1 ∧ H.Adj t.2.2.1 t.2.2.2) then (1 : ℝ) else 0 := by
      intro t _; dsimp only [ind]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
    congr 1
    unfold injP4
    congr 1; ext ⟨v1, v2, v3, v4⟩
    simp only [dom, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h13, h14, _, h24, _⟩, h12, h23, h34⟩
      exact ⟨h13, h14, h24, h12, h23, h34⟩
    · rintro ⟨h13, h14, h24, h12, h23, h34⟩
      exact ⟨⟨H.ne_of_adj h12, h13, h14, H.ne_of_adj h23, h24, H.ne_of_adj h34⟩, h12, h23, h34⟩
  -- Helper 2: Every 1-edge sum depends only on `∑ v, H.degree v`
  have h1edge : ∀ H : SimpleGraph V,
      (∑ t ∈ dom, ind H t.1 t.2.1) =
        ((Fintype.card V - 2 : ℕ) : ℝ) * ((Fintype.card V - 3 : ℕ) : ℝ) * ∑ v : V, (H.degree v : ℝ) := by
    intro H
    have hsum : (∑ t ∈ dom, ind H t.1 t.2.1) =
        ∑ v1 : V, ∑ v2 ∈ H.neighborFinset v1,
          ∑ v3 ∈ (Finset.univ.erase v1).erase v2,
            ((((Finset.univ.erase v1).erase v2).erase v3).card : ℝ) := by
      have hL : (∑ t ∈ dom, ind H t.1 t.2.1) = ((dom.filter (fun t => H.Adj t.1 t.2.1)).card : ℝ) := by
        dsimp only [ind]; rw [Finset.sum_boole]
      rw [hL]
      have hcard : (dom.filter (fun t => H.Adj t.1 t.2.1)).card =
          ∑ v1 : V, ∑ v2 ∈ H.neighborFinset v1,
            ∑ v3 ∈ (Finset.univ.erase v1).erase v2,
              (((Finset.univ.erase v1).erase v2).erase v3).card := by
        have hs : (dom.filter (fun t => H.Adj t.1 t.2.1)).card =
            ∑ t : V × V × V × V, if t ∈ dom ∧ H.Adj t.1 t.2.1 then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext t; simp [mem_filter]
        rw [hs]
        simp_rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v1 _
        have hf2 : (Finset.univ.filter (fun v2 : V => H.Adj v1 v2)) = H.neighborFinset v1 := by
          ext v2; simp [SimpleGraph.mem_neighborFinset]
        have h2 : ∑ v2 : V, ∑ v3 : V, ∑ v4 : V,
              (if (v1, v2, v3, v4) ∈ dom ∧ H.Adj v1 v2 then (1 : ℕ) else 0) =
            ∑ v2 ∈ H.neighborFinset v1, ∑ v3 : V, ∑ v4 : V,
              (if (v1, v2, v3, v4) ∈ dom then (1 : ℕ) else 0) := by
          rw [← hf2, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v2 _
          split_ifs with h12
          · simp [h12]
          · simp [h12]
        rw [h2]
        apply Finset.sum_congr rfl; intro v2 hv2
        have h12 : v1 ≠ v2 := H.ne_of_adj ((SimpleGraph.mem_neighborFinset H v1 v2).mp hv2)
        have h3 : ∑ v3 : V, ∑ v4 : V, (if (v1, v2, v3, v4) ∈ dom then (1 : ℕ) else 0) =
            ∑ v3 ∈ (Finset.univ.erase v1).erase v2,
              (((Finset.univ.erase v1).erase v2).erase v3).card := by
          have hf3 : ∀ v3 : V, (∑ v4 : V, if (v1, v2, v3, v4) ∈ dom then (1 : ℕ) else 0) =
              if v3 ∈ (Finset.univ.erase v1).erase v2 then
                (((Finset.univ.erase v1).erase v2).erase v3).card else 0 := by
            intro v3
            by_cases hv3 : v3 ∈ (Finset.univ.erase v1).erase v2
            · rw [ite_eq_left hv3]
              simp only [mem_erase, mem_univ, and_true] at hv3
              have hf4 : (Finset.univ.filter (fun v4 : V => (v1, v2, v3, v4) ∈ dom)) =
                  ((Finset.univ.erase v1).erase v2).erase v3 := by
                ext v4
                simp only [dom, mem_filter, mem_univ, true_and, mem_erase, and_true]
                constructor
                · rintro ⟨_, _, h14, _, h24, h34⟩; exact ⟨h34.symm, h24.symm, h14.symm⟩
                · rintro ⟨h43, h42, h41⟩; exact ⟨h12, hv3.2.symm, h41.symm, hv3.1.symm, h42.symm, h43.symm⟩
              rw [← hf4, Finset.card_filter]
            · rw [ite_eq_right hv3]
              apply Finset.sum_eq_zero; intro v4 _
              have hnot : (v1, v2, v3, v4) ∉ dom := by
                intro hmem; apply hv3
                simp only [dom, mem_filter, mem_univ, true_and] at hmem
                simp [hmem.2.1.symm, hmem.2.2.2.1.symm]
              simp [hnot]
          simp_rw [hf3, ← Finset.sum_filter]
          congr 1; ext v3; simp
        rw [h3]
      rw [hcard]; push_cast; rfl
    rw [hsum]
    have hinner : ∀ v1 : V, ∀ v2 ∈ H.neighborFinset v1,
        ∑ v3 ∈ (Finset.univ.erase v1).erase v2,
          ((((Finset.univ.erase v1).erase v2).erase v3).card : ℝ) =
        ((Fintype.card V - 2 : ℕ) : ℝ) * ((Fintype.card V - 3 : ℕ) : ℝ) := by
      intro v1 v2 hv2
      have h12 : v1 ≠ v2 := H.ne_of_adj ((SimpleGraph.mem_neighborFinset H v1 v2).mp hv2)
      have hc2 : ((Finset.univ.erase v1).erase v2).card = Fintype.card V - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ v2⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v1), Finset.card_univ]
        omega
      have hc3 : ∀ v3 ∈ (Finset.univ.erase v1).erase v2,
          (((Finset.univ.erase v1).erase v2).erase v3).card = Fintype.card V - 3 := by
        intro v3 hv3
        rw [Finset.card_erase_of_mem hv3, hc2]
        omega
      calc ∑ v3 ∈ (Finset.univ.erase v1).erase v2,
              ((((Finset.univ.erase v1).erase v2).erase v3).card : ℝ)
          = ∑ _v3 ∈ (Finset.univ.erase v1).erase v2, ((Fintype.card V - 3 : ℕ) : ℝ) :=
            Finset.sum_congr rfl (fun v3 hv3 => by rw [hc3 v3 hv3])
        _ = ((Fintype.card V - 2 : ℕ) : ℝ) * ((Fintype.card V - 3 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hc2]
    calc ∑ v1 : V, ∑ v2 ∈ H.neighborFinset v1,
            ∑ v3 ∈ (Finset.univ.erase v1).erase v2,
              ((((Finset.univ.erase v1).erase v2).erase v3).card : ℝ)
        = ∑ v1 : V, ∑ _v2 ∈ H.neighborFinset v1,
            ((Fintype.card V - 2 : ℕ) : ℝ) * ((Fintype.card V - 3 : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl; intro v1 _
          exact Finset.sum_congr rfl (fun v2 hv2 => hinner v1 v2 hv2)
      _ = ∑ v1 : V, (H.degree v1 : ℝ) *
            (((Fintype.card V - 2 : ℕ) : ℝ) * ((Fintype.card V - 3 : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl; intro v1 _
          rw [Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree]
      _ = ((Fintype.card V - 2 : ℕ) : ℝ) * ((Fintype.card V - 3 : ℕ) : ℝ) *
            ∑ v1 : V, (H.degree v1 : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]
  -- By symmetry of `dom` under coordinate permutations, all three 1-edge sums are equal!
  have h1edge_2 : ∀ H : SimpleGraph V, (∑ t ∈ dom, ind H t.2.1 t.2.2.1) = ∑ t ∈ dom, ind H t.1 t.2.1 := by
    intro H
    refine Finset.sum_bij (fun t _ => (t.2.1, t.2.2.1, t.1, t.2.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨v1, v2, v3, v4⟩ ht
      simp only [dom, mem_filter, mem_univ, true_and] at ht ⊢; tauto
    · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · rintro ⟨v1, v2, v3, v4⟩ ht
      exact ⟨(v3, v1, v2, v4), by simp only [dom, mem_filter, mem_univ, true_and] at ht ⊢; tauto, rfl⟩
    · intro _ _; rfl
  have h1edge_3 : ∀ H : SimpleGraph V, (∑ t ∈ dom, ind H t.2.2.1 t.2.2.2) = ∑ t ∈ dom, ind H t.1 t.2.1 := by
    intro H
    refine Finset.sum_bij (fun t _ => (t.2.2.1, t.2.2.2, t.1, t.2.1)) ?_ ?_ ?_ ?_
    · rintro ⟨v1, v2, v3, v4⟩ ht
      simp only [dom, mem_filter, mem_univ, true_and] at ht ⊢; tauto
    · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · rintro ⟨v1, v2, v3, v4⟩ ht
      exact ⟨(v3, v4, v1, v2), by simp only [dom, mem_filter, mem_univ, true_and] at ht ⊢; tauto, rfl⟩
    · intro _ _; rfl
  -- Helper 3: Cherry sum `∑_dom ind(1,2) ind(2,3)` = `(n - 3) * ∑_v d_v (d_v - 1)`
  have hcherry : ∀ H : SimpleGraph V,
      (∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1) =
        ((Fintype.card V - 3 : ℕ) : ℝ) * ∑ v : V, (H.degree v : ℝ) * ((H.degree v - 1 : ℕ) : ℝ) := by
    intro H
    have hL : (∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1) =
        ((dom.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2.1)).card : ℝ) := by
      have hpt : ∀ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1 =
          if (H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2.1) then (1 : ℝ) else 0 := by
        intro t _; dsimp only [ind]; split_ifs <;> simp_all
      rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
    rw [hL]
    have hcard : (dom.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2.1)).card =
        (Fintype.card V - 3) * ∑ v : V, H.degree v * (H.degree v - 1) := by
      have hs : (dom.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2.1)).card =
          ∑ b : V, ∑ a ∈ H.neighborFinset b, ∑ c ∈ (H.neighborFinset b).erase a,
            (((Finset.univ.erase a).erase b).erase c).card := by
        have h0 : (dom.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2.1)).card =
            ∑ t : V × V × V × V, if t ∈ dom ∧ H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2.1 then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext t; simp [mem_filter]
        rw [h0]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have ha : ∀ f : V → ℕ, ∑ a ∈ H.neighborFinset b, f a = ∑ a : V, if H.Adj a b then f a else 0 := by
          intro f; rw [← Finset.sum_filter]; congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, H.adj_comm]
        rw [ha]
        apply Finset.sum_congr rfl; intro a _
        split_ifs with hab
        · have hc : ∀ g : V → ℕ, ∑ c ∈ (H.neighborFinset b).erase a, g c =
              ∑ c : V, if H.Adj b c ∧ a ≠ c then g c else 0 := by
            intro g; rw [← Finset.sum_filter]; congr 1; ext c; simp [SimpleGraph.mem_neighborFinset, ne_comm, and_comm]
          rw [hc]
          apply Finset.sum_congr rfl; intro c _
          split_ifs with hbc
          · have hf4 : (Finset.univ.filter (fun d : V => (a, b, c, d) ∈ dom ∧ H.Adj a b ∧ H.Adj b c)) =
                ((Finset.univ.erase a).erase b).erase c := by
              ext d
              simp only [dom, mem_filter, mem_univ, true_and, mem_erase, and_true, hab, hbc.1]
              constructor
              · rintro ⟨_, _, h14, _, h24, h34⟩; exact ⟨h34.symm, h24.symm, h14.symm⟩
              · rintro ⟨h43, h42, h41⟩
                exact ⟨H.ne_of_adj hab, hbc.2, h41.symm, H.ne_of_adj hbc.1, h42.symm, h43.symm⟩
            rw [← hf4, Finset.card_filter]
          · apply Finset.sum_eq_zero; intro d _
            have hnot : ¬ ((a, b, c, d) ∈ dom ∧ H.Adj a b ∧ H.Adj b c) := by
              rintro ⟨hdom, _, hbc'⟩
              simp only [dom, mem_filter, mem_univ, true_and] at hdom
              exact hbc ⟨hbc', hdom.2.1⟩
            simp [hnot]
        · apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _
          have hnot : ¬ ((a, b, c, d) ∈ dom ∧ H.Adj a b ∧ H.Adj b c) := fun h => hab h.2.1
          simp [hnot]
      rw [hs]
      have hinner : ∀ b : V, ∀ a ∈ H.neighborFinset b, ∀ c ∈ (H.neighborFinset b).erase a,
          (((Finset.univ.erase a).erase b).erase c).card = Fintype.card V - 3 := by
        intro b a ha c hc
        have hab : a ≠ b := H.ne_of_adj ((SimpleGraph.mem_neighborFinset H b a).mp ha).symm
        have hcb : c ≠ b := H.ne_of_adj ((SimpleGraph.mem_neighborFinset H b c).mp (Finset.mem_of_mem_erase hc)).symm
        have hca : c ≠ a := (Finset.mem_erase.mp hc).1
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        have hc_mem : c ∈ (Finset.univ.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩
        rw [Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem hb_mem,
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        omega
      calc ∑ b : V, ∑ a ∈ H.neighborFinset b, ∑ c ∈ (H.neighborFinset b).erase a,
              (((Finset.univ.erase a).erase b).erase c).card
          = ∑ b : V, ∑ a ∈ H.neighborFinset b, ∑ _c ∈ (H.neighborFinset b).erase a,
              (Fintype.card V - 3) := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro a ha
            exact Finset.sum_congr rfl (fun c hc => hinner b a ha c hc)
        _ = ∑ b : V, ∑ a ∈ H.neighborFinset b, (H.degree b - 1) * (Fintype.card V - 3) := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro a ha
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha, H.card_neighborFinset_eq_degree]
        _ = ∑ b : V, H.degree b * ((H.degree b - 1) * (Fintype.card V - 3)) := by
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_const, smul_eq_mul, H.card_neighborFinset_eq_degree]
        _ = (Fintype.card V - 3) * ∑ b : V, H.degree b * (H.degree b - 1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _; ring
    rw [hcard]; push_cast; rfl
  have hcherry_2 : ∀ H : SimpleGraph V,
      (∑ t ∈ dom, ind H t.2.1 t.2.2.1 * ind H t.2.2.1 t.2.2.2) =
        ∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.1 t.2.2.1 := by
    intro H
    refine Finset.sum_bij (fun t _ => (t.2.1, t.2.2.1, t.2.2.2, t.1)) ?_ ?_ ?_ ?_
    · rintro ⟨v1, v2, v3, v4⟩ ht
      simp only [dom, mem_filter, mem_univ, true_and] at ht ⊢; tauto
    · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · rintro ⟨v1, v2, v3, v4⟩ ht
      exact ⟨(v4, v1, v2, v3), by simp only [dom, mem_filter, mem_univ, true_and] at ht ⊢; tauto, rfl⟩
    · intro _ _; rfl
  -- Helper 4: Disjoint edge pair sum `∑_dom ind(1,2) ind(3,4)` = `(∑ d_v)^2 - 2 ∑ d_v - 4 ∑ d_v(d_v - 1)`
  have hdisj_edges : ∀ H : SimpleGraph V,
      (∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.2.1 t.2.2.2) =
        (∑ v : V, (H.degree v : ℝ)) ^ 2 - 2 * (∑ v : V, (H.degree v : ℝ)) -
          4 * (∑ v : V, (H.degree v : ℝ) * ((H.degree v - 1 : ℕ) : ℝ)) := by
    intro H
    -- Total ordered pairs of directed edges `((a,b), (c,d))` has count `(∑ d_v)^2`.
    -- Subtract pairs where `{a,b} ∩ {c,d} ≠ ∅`:
    -- (i) `{a,b} = {c,d}` (2 ways: `(a,b)=(c,d)` or `(a,b)=(d,c)`): `2 * ∑ d_v`.
    -- (ii) `|{a,b} ∩ {c,d}| = 1` (4 ways: `a=c, a=d, b=c, b=d`, with the other two distinct): `4 * ∑ d_v (d_v - 1)`.
    have hL : (∑ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.2.1 t.2.2.2) =
        ((dom.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.2.1 t.2.2.2)).card : ℝ) := by
      have hpt : ∀ t ∈ dom, ind H t.1 t.2.1 * ind H t.2.2.1 t.2.2.2 =
          if (H.Adj t.1 t.2.1 ∧ H.Adj t.2.2.1 t.2.2.2) then (1 : ℝ) else 0 := by
        intro t _; dsimp only [ind]; split_ifs <;> simp_all
      rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
    rw [hL]
    let Edir : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun e => H.Adj e.1 e.2)
    have hEcard : Edir.card = ∑ v : V, H.degree v := by
      have h1 : Edir.card = ∑ v : V, (H.neighborFinset v).card := by
        have h0 : Edir.card = ∑ e : V × V, if H.Adj e.1 e.2 then 1 else 0 := by
          rw [← Finset.card_filter]
        rw [h0, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        rw [← Finset.card_filter]
        congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [h1]
      exact Finset.sum_congr rfl (fun v _ => H.card_neighborFinset_eq_degree (v := v))
    -- Partition `Edir ×ˢ Edir` into: disjoint (`S0`), identical unordered edge (`S2`), sharing 1 vertex (`S1`)
    let P := Edir ×ˢ Edir
    let S0 := P.filter (fun x => x.1.1 ≠ x.2.1 ∧ x.1.1 ≠ x.2.2 ∧ x.1.2 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2)
    let S2 := P.filter (fun x => (x.1.1 = x.2.1 ∧ x.1.2 = x.2.2) ∨ (x.1.1 = x.2.2 ∧ x.1.2 = x.2.1))
    let S1a := P.filter (fun x => x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2)
    let S1b := P.filter (fun x => x.1.1 = x.2.2 ∧ x.1.2 ≠ x.2.1)
    let S1c := P.filter (fun x => x.1.2 = x.2.1 ∧ x.1.1 ≠ x.2.2)
    let S1d := P.filter (fun x => x.1.2 = x.2.2 ∧ x.1.1 ≠ x.2.1)
    have hP_card : P.card = S0.card + S2.card + S1a.card + S1b.card + S1c.card + S1d.card := by
      have hpart : P = S0 ∪ S2 ∪ S1a ∪ S1b ∪ S1c ∪ S1d := by
        ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp only [P, S0, S2, S1a, S1b, S1c, S1d, mem_union, mem_filter, mem_product, Edir,
          mem_univ, true_and]
        constructor
        · rintro ⟨hab, hcd⟩
          have h1 := H.ne_of_adj hab; have h2 := H.ne_of_adj hcd
          by_cases hac : a = c
          · by_cases hbd : b = d
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hab, hcd⟩, Or.inl ⟨hac, hbd⟩⟩))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hab, hcd⟩, hac, hbd⟩)))
          · by_cases had : a = d
            · by_cases hbc : b = c
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hab, hcd⟩, Or.inr ⟨had, hbc⟩⟩))))
              · exact Or.inl (Or.inl (Or.inr ⟨⟨hab, hcd⟩, had, hbc⟩))
            · by_cases hbc : b = c
              · exact Or.inl (Or.inr ⟨⟨hab, hcd⟩, hbc, had⟩)
              · by_cases hbd : b = d
                · exact Or.inr ⟨⟨hab, hcd⟩, hbd, hac⟩
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hab, hcd⟩, hac, had, hbc, hbd⟩))))
        · rintro (((((h | h) | h) | h) | h) | h) <;> exact h.1
      have hdisj : ∀ (X Y : Finset ((V × V) × (V × V))), (∀ x ∈ X, x ∉ Y) → Disjoint X Y :=
        fun _ _ h => Finset.disjoint_left.mpr h
      -- Prove pairwise disjointness via `H.ne_of_adj`
      have hne_P : ∀ x ∈ P, x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 := by
        rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
        simp only [P, Edir, mem_product, mem_filter, mem_univ, true_and] at hx
        exact ⟨H.ne_of_adj hx.1, H.ne_of_adj hx.2⟩
      have hd1 : Disjoint S0 S2 := hdisj _ _ fun x h1 h2 => by
        simp only [S0, S2, mem_filter] at h1 h2; rcases h2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
      have hd2 : Disjoint (S0 ∪ S2) S1a := hdisj _ _ fun x h1 h2 => by
        simp only [S0, S2, S1a, mem_union, mem_filter] at h1 h2
        have hn := hne_P x h2.1
        rcases h1 with h1 | h1
        · exact h1.2.1 h2.2.1
        · rcases h1.2 with ⟨_, hbd⟩ | ⟨had, hbc⟩
          · exact h2.2.2 hbd
          · exact hn.2 (h2.2.1.symm.trans had)
      have hd3 : Disjoint (S0 ∪ S2 ∪ S1a) S1b := hdisj _ _ fun x h1 h2 => by
        simp only [S0, S2, S1a, S1b, mem_union, mem_filter] at h1 h2
        have hn := hne_P x h2.1
        rcases h1 with (h1 | h1) | h1
        · exact h1.2.2.1 h2.2.1
        · rcases h1.2 with ⟨hac, _⟩ | ⟨_, hbc⟩
          · exact hn.2 (hac.symm.trans h2.2.1)
          · exact h2.2.2 hbc
        · exact hn.2 (h1.2.1.symm.trans h2.2.1)
      have hd4 : Disjoint (S0 ∪ S2 ∪ S1a ∪ S1b) S1c := hdisj _ _ fun x h1 h2 => by
        simp only [S0, S2, S1a, S1b, S1c, mem_union, mem_filter] at h1 h2
        have hn := hne_P x h2.1
        rcases h1 with ((h1 | h1) | h1) | h1
        · exact h1.2.2.2.1 h2.2.1
        · rcases h1.2 with ⟨hac, _⟩ | ⟨had, _⟩
          · exact hn.1 (hac.trans h2.2.1.symm)
          · exact h2.2.2 had
        · exact hn.1 (h1.2.1.trans h2.2.1.symm)
        · exact h1.2.2 h2.2.1
      have hd5 : Disjoint (S0 ∪ S2 ∪ S1a ∪ S1b ∪ S1c) S1d := hdisj _ _ fun x h1 h2 => by
        simp only [S0, S2, S1a, S1b, S1c, S1d, mem_union, mem_filter] at h1 h2
        have hn := hne_P x h2.1
        rcases h1 with (((h1 | h1) | h1) | h1) | h1
        · exact h1.2.2.2.2 h2.2.1
        · rcases h1.2 with ⟨hac, _⟩ | ⟨had, _⟩
          · exact h2.2.2 hac
          · exact hn.1 (had.trans h2.2.1.symm)
        · exact h1.2.2 h2.2.1
        · exact hn.1 (h1.2.1.trans h2.2.1.symm)
        · exact hn.2 (h1.2.1.symm.trans h2.2.1)
      conv_lhs => rw [hpart]
      rw [Finset.card_union_of_disjoint hd5, Finset.card_union_of_disjoint hd4,
          Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1]
    have hS0 : S0.card = (dom.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.2.1 t.2.2.2)).card := by
      refine Finset.card_bij (fun x _ => (x.1.1, x.1.2, x.2.1, x.2.2)) ?_ ?_ ?_
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
        simp only [S0, P, Edir, dom, mem_filter, mem_product, mem_univ, true_and] at hx ⊢
        exact ⟨⟨H.ne_of_adj hx.1.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, H.ne_of_adj hx.1.2⟩,
          hx.1.1, hx.1.2⟩
      · rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ _ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ _ h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      · rintro ⟨a, b, c, d⟩ ht
        simp only [dom, mem_filter, mem_univ, true_and] at ht
        exact ⟨((a, b), (c, d)), by simp [S0, P, Edir, ht.2.1, ht.2.2, ht.1.2.1, ht.1.2.2.1,
          ht.1.2.2.2.1, ht.1.2.2.2.2.1], rfl⟩
    have hS2 : S2.card = 2 * Edir.card := by
      have h2 : S2.card = (Edir ×ˢ (Finset.univ : Finset Bool)).card := by
        refine Finset.card_bij (fun x _ => (x.1, decide (x.1.1 = x.2.1))) ?_ ?_ ?_
        · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
          simp only [S2, P, mem_filter, mem_product] at hx ⊢
          exact ⟨hx.1.1, Finset.mem_univ _⟩
        · rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ h1 ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h2 heq
          simp only [S2, P, Edir, mem_filter, mem_product, mem_univ, true_and] at h1 h2
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, hbool⟩
          have hne := H.ne_of_adj h1.1.1
          rcases h1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exfalso; simp [hne] at hbool
          · exfalso; simp [hne] at hbool
          · rfl
        · rintro ⟨⟨a, b⟩, flg⟩ hf
          simp only [mem_product, mem_univ, and_true] at hf
          have hab : H.Adj a b := (Finset.mem_filter.mp hf).2
          cases flg
          · refine ⟨((a, b), (b, a)), ?_, by simp [H.ne_of_adj hab]⟩
            simp [S2, P, Edir, hab, hab.symm]
          · refine ⟨((a, b), (a, b)), ?_, by simp⟩
            simp [S2, P, Edir, hab]
      rw [h2, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    have hS1a : S1a.card = ∑ v : V, H.degree v * (H.degree v - 1) := by
      have h1 : S1a.card = ∑ v : V, ∑ b ∈ H.neighborFinset v, ((H.neighborFinset v).erase b).card := by
        have h0 : S1a.card = ∑ x : (V × V) × (V × V), if x ∈ S1a then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext x; simp
        rw [h0, Fintype.sum_prod_type, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        have hb : ∀ g : V → ℕ, ∑ b ∈ H.neighborFinset v, g b = ∑ b : V, if H.Adj v b then g b else 0 := by
          intro g; rw [← Finset.sum_filter]; congr 1; ext b; simp [SimpleGraph.mem_neighborFinset]
        rw [hb]
        apply Finset.sum_congr rfl; intro b _
        split_ifs with hvb
        · rw [Fintype.sum_prod_type]
          have hsum_c : ∑ c : V, ∑ d : V, (if ((v, b), (c, d)) ∈ S1a then (1 : ℕ) else 0) =
              ∑ d : V, if ((v, b), (v, d)) ∈ S1a then (1 : ℕ) else 0 := by
            rw [Finset.sum_eq_single v]
            · intro c _ hcv
              apply Finset.sum_eq_zero; intro d _
              have hnot : ((v, b), (c, d)) ∉ S1a := by simp [S1a, hcv.symm]
              simp [hnot]
            · intro hv; exact absurd (Finset.mem_univ v) hv
          rw [hsum_c]
          have hd : (Finset.univ.filter (fun d : V => ((v, b), (v, d)) ∈ S1a)) =
              (H.neighborFinset v).erase b := by
            ext d
            simp only [S1a, P, Edir, mem_filter, mem_product, mem_univ, true_and, mem_erase,
              SimpleGraph.mem_neighborFinset, hvb, true_and]
            constructor
            · rintro ⟨hvd, hbd⟩; exact ⟨hbd.symm, hvd⟩
            · rintro ⟨hdb, hvd⟩; exact ⟨hvd, hdb.symm⟩
          rw [← hd, Finset.card_filter]
        · apply Finset.sum_eq_zero; intro e _
          have hnot : ((v, b), e) ∉ S1a := by simp [S1a, P, Edir, hvb]
          simp [hnot]
      rw [h1]
      apply Finset.sum_congr rfl; intro v _
      calc ∑ b ∈ H.neighborFinset v, ((H.neighborFinset v).erase b).card
          = ∑ _b ∈ H.neighborFinset v, (H.degree v - 1) := by
            apply Finset.sum_congr rfl; intro b hb
            rw [Finset.card_erase_of_mem hb, H.card_neighborFinset_eq_degree]
        _ = H.degree v * (H.degree v - 1) := by
            rw [Finset.sum_const, smul_eq_mul, H.card_neighborFinset_eq_degree]
    have hS1b : S1b.card = S1a.card := by
      refine Finset.card_bij (fun x _ => (x.1, (x.2.2, x.2.1))) ?_ ?_ ?_
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
        simp only [S1b, S1a, P, Edir, mem_filter, mem_product, mem_univ, true_and] at hx ⊢
        exact ⟨⟨hx.1.1, hx.1.2.symm⟩, hx.2.1, hx.2.2⟩
      · rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ _ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ _ h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
        simp only [S1a, P, Edir, mem_filter, mem_product, mem_univ, true_and] at hx
        exact ⟨((a, b), (d, c)), by
          simp only [S1b, P, Edir, mem_filter, mem_product, mem_univ, true_and]
          exact ⟨⟨hx.1.1, hx.1.2.symm⟩, hx.2.1, hx.2.2⟩, rfl⟩
    have hS1c : S1c.card = S1a.card := by
      refine Finset.card_bij (fun x _ => ((x.1.2, x.1.1), x.2)) ?_ ?_ ?_
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
        simp only [S1c, S1a, P, Edir, mem_filter, mem_product, mem_univ, true_and] at hx ⊢
        exact ⟨⟨hx.1.1.symm, hx.1.2⟩, hx.2.1, hx.2.2⟩
      · rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ _ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ _ h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
        simp only [S1a, P, Edir, mem_filter, mem_product, mem_univ, true_and] at hx
        exact ⟨((b, a), (c, d)), by
          simp only [S1c, P, Edir, mem_filter, mem_product, mem_univ, true_and]
          exact ⟨⟨hx.1.1.symm, hx.1.2⟩, hx.2.1, hx.2.2⟩, rfl⟩
    have hS1d : S1d.card = S1a.card := by
      refine Finset.card_bij (fun x _ => ((x.1.2, x.1.1), (x.2.2, x.2.1))) ?_ ?_ ?_
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
        simp only [S1d, S1a, P, Edir, mem_filter, mem_product, mem_univ, true_and] at hx ⊢
        exact ⟨⟨hx.1.1.symm, hx.1.2.symm⟩, hx.2.1, hx.2.2⟩
      · rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ _ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ _ h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
        simp only [S1a, P, Edir, mem_filter, mem_product, mem_univ, true_and] at hx
        exact ⟨((b, a), (d, c)), by
          simp only [S1d, P, Edir, mem_filter, mem_product, mem_univ, true_and]
          exact ⟨⟨hx.1.1.symm, hx.1.2.symm⟩, hx.2.1, hx.2.2⟩, rfl⟩
    have hP_eq : P.card = (∑ v : V, H.degree v) ^ 2 := by
      dsimp only [P]; rw [Finset.card_product, hEcard, sq]
    have hnat : (dom.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.2.1 t.2.2.2)).card +
        2 * (∑ v : V, H.degree v) + 4 * (∑ v : V, H.degree v * (H.degree v - 1)) =
        (∑ v : V, H.degree v) ^ 2 := by
      rw [← hP_eq, hP_card, hS0, hS2, hEcard, hS1b, hS1c, hS1d, hS1a]
      ring
    have hreal : ((dom.filter (fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.2.1 t.2.2.2)).card : ℝ) +
        2 * (∑ v : V, (H.degree v : ℝ)) + 4 * (∑ v : V, (H.degree v : ℝ) * ((H.degree v - 1 : ℕ) : ℝ)) =
        (∑ v : V, (H.degree v : ℝ)) ^ 2 := by
      exact_mod_cast hnat
    linarith
  -- Now substitute everything into `psiP4 p H₁ - psiP4 p H₂`!
  rw [hexpand H₁, hexpand H₂, htop H₁, htop H₂,
      h1edge_2 H₁, h1edge_3 H₁, h1edge H₁,
      h1edge_2 H₂, h1edge_3 H₂, h1edge H₂,
      hcherry_2 H₁, hcherry H₁,
      hcherry_2 H₂, hcherry H₂,
      hdisj_edges H₁, hdisj_edges H₂]
  have hs1 : (∑ v : V, (H₁.degree v : ℝ)) = ∑ v : V, (H₂.degree v : ℝ) :=
    Finset.sum_congr rfl (fun v _ => by rw [hdeg v])
  have hs2 : (∑ v : V, (H₁.degree v : ℝ) * ((H₁.degree v - 1 : ℕ) : ℝ)) =
      ∑ v : V, (H₂.degree v : ℝ) * ((H₂.degree v - 1 : ℕ) : ℝ) :=
    Finset.sum_congr rfl (fun v _ => by rw [hdeg v])
  rw [hs1, hs2]
  ring

/-- **Proposition 2 (`P₄` Witness on `Fin 6`):**
`C₆` and `2C₃` have the **exact same degree sequence** (`2`-regular on `Fin 6`) and
distinct `P₄` counts (`injP4 C₆ = 12`, `injP4 2C₃ = 0`, i.e., `6` vs `0` unlabelled `P₄`s). -/
theorem c6_vs_2c3_deg_and_P4 :
    (∀ v : Fin 6, graphC6.degree v = 2) ∧
    (∀ v : Fin 6, graph2C3.degree v = 2) ∧
    injP4 graphC6 = 12 ∧
    injP4 graph2C3 = 0 := by
  have h1 : ∀ v : Fin 6, graphC6.degree v = 2 := by
    intro v
    rw [← graphC6.card_neighborFinset_eq_degree]
    have hnb : graphC6.neighborFinset v =
        Finset.univ.filter (fun w : Fin 6 => (v.val + 1) % 6 = w.val ∨ (w.val + 1) % 6 = v.val) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp [graphC6]
    rw [hnb]
    fin_cases v <;> decide
  have h2 : ∀ v : Fin 6, graph2C3.degree v = 2 := by
    intro v
    rw [← graph2C3.card_neighborFinset_eq_degree]
    have hnb : graph2C3.neighborFinset v =
        Finset.univ.filter (fun w : Fin 6 => v ≠ w ∧ v.val / 3 = w.val / 3) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp [graph2C3]
    rw [hnb]
    fin_cases v <;> decide
  have hC3_C6 : injC3 graphC6 = 0 := by
    unfold injC3
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ _
    simp only [graphC6]
    omega
  have hP4_C6 : injP4 graphC6 = 12 := by
    have hreg := regular_injP4_add_injC3 graphC6 (d := 2) h1
    rw [hC3_C6, Fintype.card_fin] at hreg
    omega
  have hP4_2C3 : injP4 graph2C3 = 0 := by
    unfold injP4
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ _
    simp only [graph2C3, ne_eq, Fin.mk.injEq]
    omega
  exact ⟨h1, h2, hP4_C6, hP4_2C3⟩

/-- **Proposition 2 (`Ψ_{P₄}` is NOT Degree-Sequence Measurable):**
For every `p ∈ (0, 1)`, `Ψ_{P₄}(C₆) ≠ Ψ_{P₄}(2C₃)` despite `C₆` and `2C₃` having identical
degree sequence `(2, 2, 2, 2, 2, 2)`. -/
theorem psiP4_not_degMeasurable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    psiP4 p graphC6 ≠ psiP4 p graph2C3 := by
  rcases c6_vs_2c3_deg_and_P4 with ⟨hd1, hd2, hp1', hp2'⟩
  have hdiff := psiP4_sub_eq_of_degree_eq p (fun v => (hd1 v).trans (hd2 v).symm)
  rw [hp1', hp2'] at hdiff
  have hba_pos : 0 < walshEdgeVal p - walshNonEdgeVal p := by
    unfold walshEdgeVal walshNonEdgeVal
    have h1 : 0 < Real.sqrt ((1 - p) / p) := Real.sqrt_pos.mpr (div_pos (by linarith) hp0)
    have h2 : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.mpr (div_pos hp0 (by linarith))
    linarith
  have hpos : 0 < (1 / 2 : ℝ) * (walshEdgeVal p - walshNonEdgeVal p) ^ 3 * ((12 : ℝ) - 0) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hba_pos 3)) (by norm_num)
  intro heq
  rw [heq, sub_self] at hdiff
  norm_num at hdiff
  linarith

end P4Witness

end DegSeqVizing
