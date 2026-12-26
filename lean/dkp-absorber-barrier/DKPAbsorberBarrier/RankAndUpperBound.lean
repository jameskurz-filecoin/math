module

public import DKPAbsorberBarrier.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

/-!
# Weighted Bipartite Rank Inequality and Rooted-Density Concatenation Engine

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes the two core algebraic and density engines underlying the complete resolution of
Delcourt–Kelly–Postle Conjecture 11.3 (`d_abs(K_q) = q` for every integer `q ≥ 3`):

1. **Weighted Bipartite Rank Inequality over an Arbitrary Field `K`** (including characteristic `2`):
   For any connected finite bipartite multigraph on `I ⊔ J` with edge set `E`, multiplicity matrix
   `M : Matrix I J K`, and nonzero row scalars `w : I → K` whose weighted matrix `diag(w) · M`
   has zero row sums and zero column sums,
   `2 * (|I| + |J| - 1 - rank M) ≤ |E|`.
   This is the exact finite-field engine behind the lower bound `e(G) ≥ q |V(G)| - 2q` for all
   `q ≥ 6` (and the pure twin-paired bound `L ≥ 2v - 4` for all `q ≥ 4`).

2. **Rooted `2`-Density Concatenation & Upper-Bound Engine (`d_abs(K_q) ≤ q`):**
   - `concatenation_preserves_density`: Adding a layer `G₂` whose rooted and ordinary `2`-density
     relative to `R ∪ V(G₁)` is at most `num / den` (`1 ≤ num / den`) preserves both bounds on
     `G₁ ∪ G₂` relative to `R` (the concatenation principle of DKP Lemma 5.1).
   - `star_transformer_rooted_bound` and `star_transformer_ordinary_bound_le_one_root`: The
     arithmetic density-preservation steps for depth-`k` star transformers at `q + 1 / (2(k - 1))`.
   - `bridge_gadget_density_ge_five` and `four_degenerate_card_bound`: The arithmetic bridge-layer
     density step for `q ≥ 5` (`(q + 5)/2 ≤ q`) and the graph-level `4`-degeneracy induction
     (`|G| + 10 ≤ 4 * |V|` for `|V| ≥ 4`) used in the merged `q = 4` layer.
   - `upper_density_arbitrarily_close_to_q`: For every `q ≥ 3` and `ε > 0`, there exists `k ≥ 2`
     with `q + 1 / (2(k - 1)) ≤ q + ε`.
-/

@[expose] public section

namespace DKPAbsorberBarrier.RankAndUpperBound

open Matrix Finset

/-! ### Part 1: Weighted Bipartite Rank Inequality over Any Field `K` -/

section WeightedBipartiteRank

variable {K : Type*} [Field K]
variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
variable [DecidableEq I] [DecidableEq J] [DecidableEq E]

/-- Oriented vertex–edge incidence matrix `B : Matrix (I ⊕ J) E K` of a bipartite multigraph
with edge endpoints `src : E → I` and `dst : E → J`. -/
def bipIncMatrix (src : E → I) (dst : E → J) : Matrix (I ⊕ J) E K :=
  fun v e => match v with
    | Sum.inl i => if src e = i then 1 else 0
    | Sum.inr j => if dst e = j then -1 else 0

/-- Edge multiplicity matrix `M : Matrix I J K` over `K` counting edges between `i ∈ I` and `j ∈ J`. -/
def bipMultMatrix (src : E → I) (dst : E → J) : Matrix I J K :=
  fun i j => ∑ e : E, if src e = i ∧ dst e = j then (1 : K) else 0

/-- Undirected adjacency on `I ⊕ J` induced by the bipartite multigraph `(src, dst)`. -/
def bipAdj (src : E → I) (dst : E → J) (u v : I ⊕ J) : Prop :=
  ∃ e : E, (u = Sum.inl (src e) ∧ v = Sum.inr (dst e)) ∨
           (u = Sum.inr (dst e) ∧ v = Sum.inl (src e))

/-- Connectivity of the bipartite multigraph on `I ⊕ J`. -/
def IsBipConnected (src : E → I) (dst : E → J) : Prop :=
  ∀ u v : I ⊕ J, Relation.ReflTransGen (bipAdj src dst) u v

omit [Fintype E] [DecidableEq E] in
/-- A vector `f : I ⊕ J → K` in `ker (Bᵀ)` satisfies `f (inl (src e)) = f (inr (dst e))` for all `e`. -/
lemma ker_bipIncTranspose_edge_eq (src : E → I) (dst : E → J) (f : I ⊕ J → K)
    (hf : (bipIncMatrix (K := K) src dst)ᵀ.mulVec f = 0) (e : E) :
    f (Sum.inl (src e)) = f (Sum.inr (dst e)) := by
  have h0 := congrFun hf e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
    Fintype.sum_sum_type, bipIncMatrix] at h0
  have h1 : (∑ i : I, (if src e = i then (1 : K) else 0) * f (Sum.inl i)) = f (Sum.inl (src e)) := by
    rw [Finset.sum_eq_single (src e)]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ j : J, (if dst e = j then (-1 : K) else 0) * f (Sum.inr j)) = -f (Sum.inr (dst e)) := by
    rw [Finset.sum_eq_single (dst e)]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2] at h0
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)

omit [Fintype E] [DecidableEq E] in
/-- If the bipartite multigraph is connected, every vector in `ker (Bᵀ)` is constant,
so `finrank K (ker (Bᵀ).mulVecLin) ≤ 1`. -/
lemma finrank_ker_bipIncTranspose_le_one (src : E → I) (dst : E → J)
    (hConn : IsBipConnected src dst) :
    Module.finrank K (LinearMap.ker (bipIncMatrix (K := K) src dst)ᵀ.mulVecLin) ≤ 1 := by
  by_cases hne : Nonempty (I ⊕ J)
  · obtain ⟨v₀⟩ := hne
    -- Every `f ∈ ker (Bᵀ)` satisfies `f u = f v₀` for all `u`, so `f ↦ f v₀` is injective into `K`!
    let eval₀ : LinearMap.ker (bipIncMatrix (K := K) src dst)ᵀ.mulVecLin →ₗ[K] K :=
      { toFun := fun f => f.1 v₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective eval₀ := by
      intro ⟨f, hf⟩ ⟨g, hg⟩ heq
      ext u
      have hconst : ∀ h : I ⊕ J → K, (bipIncMatrix (K := K) src dst)ᵀ.mulVec h = 0 →
          ∀ v, h v = h v₀ := by
        intro h hh v
        have hpath := hConn v₀ v
        induction hpath with
        | refl => rfl
        | tail _ hstep ih =>
          rw [← ih]
          rcases hstep with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact (ker_bipIncTranspose_edge_eq src dst h hh e).symm
          · exact ker_bipIncTranspose_edge_eq src dst h hh e
      have hf' := hconst f (LinearMap.mem_ker.mp hf) u
      have hg' := hconst g (LinearMap.mem_ker.mp hg) u
      exact hf'.trans ((show f v₀ = g v₀ from heq).trans hg'.symm)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_self] using hle
  · have hEmpty : IsEmpty (I ⊕ J) := not_nonempty_iff.mp hne
    have : Subsingleton (LinearMap.ker (bipIncMatrix (K := K) src dst)ᵀ.mulVecLin) :=
      ⟨fun a b => Subtype.ext (funext fun x => hEmpty.elim x)⟩
    rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le 1

/-- Block-matrix computation of `B * diag(w ∘ src) * Bᵀ` when `diag(w) * M` has zero row and column sums:
it equals `[[0, -W_M], [-W_Mᵀ, 0]]`, where `W_M i j = w i * M i j`. -/
lemma bipLaplacian_eq_offDiag (src : E → I) (dst : E → J) (w : I → K)
    (hRow : ∀ i : I, ∑ j : J, w i * bipMultMatrix (K := K) src dst i j = 0)
    (hCol : ∀ j : J, ∑ i : I, w i * bipMultMatrix (K := K) src dst i j = 0) :
    let B := bipIncMatrix (K := K) src dst
    let DW : Matrix E E K := Matrix.diagonal (fun e => w (src e))
    let WM : Matrix I J K := fun i j => w i * bipMultMatrix (K := K) src dst i j
    B * DW * Bᵀ = Matrix.fromBlocks 0 (-WM) (-WMᵀ) 0 := by
  intro B DW WM
  ext u v
  rw [Matrix.mul_apply]
  simp only [DW, Matrix.mul_diagonal, Matrix.transpose_apply]
  cases u with
  | inl i₁ =>
    cases v with
    | inl i₂ =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, B, bipIncMatrix]
      by_cases h12 : i₁ = i₂
      · subst h12
        have hsum : (∑ e : E, (if src e = i₁ then (1 : K) else 0) * w (src e) *
            (if src e = i₁ then 1 else 0)) =
            ∑ j : J, w i₁ * bipMultMatrix (K := K) src dst i₁ j := by
          simp only [bipMultMatrix, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_eq_single (dst e)]
          · by_cases h : src e = i₁ <;> simp [h]
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hRow i₁]
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases h1 : src e = i₁
        · simp [h1, h12]
        · simp [h1]
    | inr j =>
      rw [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
      simp only [B, bipIncMatrix, WM, bipMultMatrix]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : src e = i₁ <;> by_cases h2 : dst e = j <;> simp [h1, h2]
  | inr j₁ =>
    cases v with
    | inl i =>
      rw [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply]
      simp only [B, bipIncMatrix, WM, bipMultMatrix]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : src e = i <;> by_cases h2 : dst e = j₁ <;> simp [h1, h2]
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, B, bipIncMatrix]
      by_cases h12 : j₁ = j₂
      · subst h12
        have hsum : (∑ e : E, (if dst e = j₁ then (-1 : K) else 0) * w (src e) *
            (if dst e = j₁ then -1 else 0)) =
            ∑ i : I, w i * bipMultMatrix (K := K) src dst i j₁ := by
          simp only [bipMultMatrix, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_eq_single (src e)]
          · by_cases h : dst e = j₁ <;> simp [h]
          · intro i _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hCol j₁]
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases h1 : dst e = j₁
        · simp [h1, h12]
        · simp [h1]

omit [DecidableEq I] [DecidableEq J] in
/-- The rank of the off-diagonal block matrix `[[0, -A], [-Aᵀ, 0]]` equals `2 * rank A`. -/
lemma rank_fromBlocks_offDiag (A : Matrix I J K) :
    (Matrix.fromBlocks (0 : Matrix I I K) (-A) (-Aᵀ) (0 : Matrix J J K)).rank = 2 * A.rank := by
  let L := Matrix.fromBlocks (0 : Matrix I I K) (-A) (-Aᵀ) (0 : Matrix J J K)
  -- Express `range L.mulVecLin` via the linear equiv `(I ⊕ J → K) ≃ₗ[K] (I → K) × (J → K)`:
  -- `(L *ᵥ f) (inl i) = (-A *ᵥ (f ∘ inr)) i` and `(L *ᵥ f) (inr j) = (-Aᵀ *ᵥ (f ∘ inl)) j`!
  let eSplit : (I ⊕ J → K) ≃ₗ[K] (I → K) × (J → K) :=
    LinearEquiv.sumArrowLequivProdArrow I J K K
  have hL_range : LinearMap.range L.mulVecLin =
      (Submodule.prod (LinearMap.range (-A).mulVecLin) (LinearMap.range (-Aᵀ).mulVecLin)).comap
        eSplit.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.mem_prod]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x ∘ Sum.inr, ?_⟩, ⟨x ∘ Sum.inl, ?_⟩⟩
      · ext i
        change ((-A).mulVec (x ∘ Sum.inr)) i = (L.mulVec x) (Sum.inl i)
        simp [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · ext j
        change ((-Aᵀ).mulVec (x ∘ Sum.inl)) j = (L.mulVec x) (Sum.inr j)
        simp [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro ⟨⟨xJ, hxJ⟩, ⟨xI, hxI⟩⟩
      refine ⟨Sum.elim xI xJ, ?_⟩
      ext u
      cases u with
      | inl i =>
        have h := congrFun hxJ i
        simpa [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, eSplit] using h
      | inr j =>
        have h := congrFun hxI j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h
        simpa [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, eSplit] using h
  have hcomap : ∀ P : Submodule K ((I → K) × (J → K)),
      Module.finrank K (P.comap eSplit.toLinearMap) = Module.finrank K P := by
    intro P
    exact LinearEquiv.finrank_eq
      { toFun := fun x => ⟨eSplit x.1, x.2⟩
        invFun := fun y => ⟨eSplit.symm y.1, by simp [y.2]⟩
        left_inv := fun x => Subtype.ext (eSplit.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eSplit.apply_symm_apply y.1)
        map_add' := fun _ _ => Subtype.ext (map_add eSplit _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul eSplit _ _) }
  have hprod_finrank : ∀ (P : Submodule K (I → K)) (Q : Submodule K (J → K)),
      Module.finrank K (P.prod Q) = Module.finrank K P + Module.finrank K Q := by
    intro P Q
    have heq : Module.finrank K (P.prod Q) = Module.finrank K (P × Q) :=
      LinearEquiv.finrank_eq
        { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    rw [heq, Module.finrank_prod]
  have hrank : L.rank = (-A).rank + (-Aᵀ).rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin, hL_range, hcomap, hprod_finrank]
  have hneg : (-A).rank = A.rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
    have hEq : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
      ext y; simp only [LinearMap.mem_range]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨-x, by simp [Matrix.mulVec_neg]⟩
      · rintro ⟨x, rfl⟩; exact ⟨-x, by simp [Matrix.mulVec_neg]⟩
    rw [hEq]
  have hnegT : (-Aᵀ).rank = A.rank := by
    have h1 : (-Aᵀ).rank = (Aᵀ).rank := by
      rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
      have hEq : LinearMap.range (-Aᵀ).mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
        ext y; simp only [LinearMap.mem_range]
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
        · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
      rw [hEq]
    rw [h1, Matrix.rank_transpose]
  change L.rank = 2 * A.rank
  omega

omit [DecidableEq J] in
/-- Left multiplication by an invertible diagonal matrix preserves matrix rank. -/
lemma rank_diagonal_mul_eq (w : I → K) (hw : ∀ i, w i ≠ 0) (M : Matrix I J K) :
    (Matrix.diagonal w * M).rank = M.rank := by
  have hle1 : (Matrix.diagonal w * M).rank ≤ M.rank := Matrix.rank_mul_le_right _ _
  have hinv : Matrix.diagonal (fun i => (w i)⁻¹) * (Matrix.diagonal w * M) = M := by
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i => (w i)⁻¹ * w i) = (1 : Matrix I I K) := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      split_ifs with h
      · exact inv_mul_cancel₀ (hw i)
      · rfl
    rw [h1, Matrix.one_mul]
  have hle2 : M.rank ≤ (Matrix.diagonal w * M).rank := by
    conv_lhs => rw [← hinv]
    exact Matrix.rank_mul_le_right _ _
  omega

/-- **Weighted Bipartite Rank Inequality (All Characteristics):**
For any connected finite bipartite multigraph on `I ⊔ J` with edge set `E`, multiplicity matrix
`M = bipMultMatrix src dst` over any field `K` (including characteristic `2`), and nonzero row
scalars `w : I → K` whose weighted matrix `diag(w) · M` has zero row sums and zero column sums,
\[
  2\bigl(|I| + |J| - 1 - \operatorname{rank}_K(M)\bigr) \;\le\; |E|.
\] -/
theorem weighted_bipartite_rank_bound (src : E → I) (dst : E → J)
    (hConn : IsBipConnected src dst)
    (w : I → K) (hw : ∀ i, w i ≠ 0)
    (hRow : ∀ i : I, ∑ j : J, w i * bipMultMatrix (K := K) src dst i j = 0)
    (hCol : ∀ j : J, ∑ i : I, w i * bipMultMatrix (K := K) src dst i j = 0) :
    2 * (Fintype.card I + Fintype.card J) ≤
      Fintype.card E + 2 + 2 * (bipMultMatrix (K := K) src dst).rank := by
  let B := bipIncMatrix (K := K) src dst
  let DW : Matrix E E K := Matrix.diagonal (fun e => w (src e))
  let M := bipMultMatrix (K := K) src dst
  let WM : Matrix I J K := Matrix.diagonal w * M
  have hWM_eq : WM = fun i j => w i * M i j := by
    ext i j; simp [WM, Matrix.diagonal_mul]
  have hLap : B * DW * Bᵀ = Matrix.fromBlocks 0 (-WM) (-WMᵀ) 0 := by
    rw [hWM_eq]
    exact bipLaplacian_eq_offDiag src dst w hRow hCol
  let L := B * DW * Bᵀ
  have hL_rank : L.rank = 2 * M.rank := by
    change (B * DW * Bᵀ).rank = 2 * M.rank
    rw [hLap, rank_fromBlocks_offDiag, rank_diagonal_mul_eq w hw M]
  -- Rank-nullity on `L`: `rank L + finrank (ker L) = |I| + |J|`
  have hRN_L : L.rank + Module.finrank K (LinearMap.ker L.mulVecLin) =
      Fintype.card I + Fintype.card J := by
    have h := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_sum] at h
    exact h
  -- Define `φ : ker L →ₗ[K] ker B` via `f ↦ DW *ᵥ (Bᵀ *ᵥ f)`!
  let φ : LinearMap.ker L.mulVecLin →ₗ[K] LinearMap.ker B.mulVecLin :=
    { toFun := fun f =>
        ⟨DW.mulVec (Bᵀ.mulVec f.1), by
          rw [LinearMap.mem_ker]
          change B.mulVec (DW.mulVec (Bᵀ.mulVec f.1)) = 0
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          exact LinearMap.mem_ker.mp f.2⟩
      map_add' := fun f g => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c f => Subtype.ext (by simp [Matrix.mulVec_smul]) }
  -- `ker φ` injects into `ker (Bᵀ)` because `DW` is invertible!
  let incl : LinearMap.ker φ →ₗ[K] LinearMap.ker Bᵀ.mulVecLin :=
    { toFun := fun f =>
        ⟨f.1.1, by
          rw [LinearMap.mem_ker]
          have h0 : DW.mulVec (Bᵀ.mulVec f.1.1) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp f.2)
          ext e
          have he := congrFun h0 e
          simp only [DW, Matrix.mulVec_diagonal, Pi.zero_apply] at he
          exact (mul_eq_zero.mp he).resolve_left (hw (src e))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hincl_inj : Function.Injective incl := fun a b hab =>
    Subtype.ext (Subtype.ext (congrArg (fun x => x.1) hab))
  have hker_phi_le : Module.finrank K (LinearMap.ker φ) ≤
      Module.finrank K (LinearMap.ker Bᵀ.mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective hincl_inj
  have hrange_phi_le : Module.finrank K (LinearMap.range φ) ≤
      Module.finrank K (LinearMap.ker B.mulVecLin) :=
    Submodule.finrank_le (LinearMap.range φ)
  have hRN_phi := LinearMap.finrank_range_add_finrank_ker φ
  -- Rank-nullity on `B` and `Bᵀ` (`B.rank = Bᵀ.rank`)!
  have hRN_B : B.rank + Module.finrank K (LinearMap.ker B.mulVecLin) = Fintype.card E := by
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at h
    exact h
  have hRN_BT : Bᵀ.rank + Module.finrank K (LinearMap.ker Bᵀ.mulVecLin) =
      Fintype.card I + Fintype.card J := by
    have h := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_sum] at h
    exact h
  have hB_rank_eq : B.rank = Bᵀ.rank := (Matrix.rank_transpose B).symm
  have hkerBT_le1 : Module.finrank K (LinearMap.ker Bᵀ.mulVecLin) ≤ 1 :=
    finrank_ker_bipIncTranspose_le_one src dst hConn
  change 2 * (Fintype.card I + Fintype.card J) ≤ Fintype.card E + 2 + 2 * M.rank
  omega

end WeightedBipartiteRank

/-! ### Part 2: Rooted `2`-Density Concatenation & Upper-Bound Engine -/

section RootedDensityConcatenation

variable {V : Type*} [DecidableEq V]

/-- A simple edge set `G` with root vertex set `R` satisfies the integer-scaled rooted and
ordinary `2`-density bound `num / den` if:
1. (Rooted bound) `den * |H| ≤ num * |V(H) \ R|` for every `H ⊆ G`;
2. (Ordinary `2`-density bound) `den * |H| ≤ num * (|V(H)| - 2) + den` for every `H ⊆ G`
   with `|V(H)| ≥ 3` (and note this automatically holds for `|V(H)| = 2` since `|H| ≤ 1`). -/
def HasRooted2Density (G : Finset (Finset V)) (R : Finset V) (num den : ℕ) : Prop :=
  (∀ H ⊆ G, den * H.card ≤ num * (vertsOf H \ R).card) ∧
  (∀ H ⊆ G, 3 ≤ (vertsOf H).card → den * H.card ≤ num * ((vertsOf H).card - 2) + den)

/-- **Concatenation Principle (DKP Lemma 5.1):**
If `G₁` satisfies `HasRooted2Density G₁ R num den` (with `den ≤ num` and `G₁` simple),
and a new edge-disjoint layer `G₂` satisfies `HasRooted2Density G₂ (R ∪ vertsOf G₁) num den`,
then `G₁ ∪ G₂` satisfies `HasRooted2Density (G₁ ∪ G₂) R num den`! -/
theorem concatenation_preserves_density {G₁ G₂ : Finset (Finset V)} {R : Finset V} {num den : ℕ}
    (hSimple1 : IsSimpleEdgeSet G₁)
    (h1 : HasRooted2Density G₁ R num den)
    (h2 : HasRooted2Density G₂ (R ∪ vertsOf G₁) num den) :
    HasRooted2Density (G₁ ∪ G₂) R num den := by
  constructor
  · -- Part 1: Rooted bound adds!
    intro H hHsub
    let H₁ := H ∩ G₁
    let H₂ := H ∩ G₂
    have hH1sub : H₁ ⊆ G₁ := Finset.inter_subset_right
    have hH2sub : H₂ ⊆ G₂ := Finset.inter_subset_right
    have hHcov : H ⊆ H₁ ∪ H₂ := fun e he => by
      rcases Finset.mem_union.mp (hHsub he) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, h⟩)
    have hcard : H.card ≤ H₁.card + H₂.card :=
      (Finset.card_le_card hHcov).trans (Finset.card_union_le H₁ H₂)
    have hb1 := h1.1 H₁ hH1sub
    have hb2 := h2.1 H₂ hH2sub
    -- `vertsOf H₁ \ R` and `vertsOf H₂ \ (R ∪ vertsOf G₁)` are disjoint subsets of `vertsOf H \ R`!
    have hdisj : Disjoint (vertsOf H₁ \ R) (vertsOf H₂ \ (R ∪ vertsOf G₁)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hvG1 : v ∈ vertsOf G₁ := vertsOf_subset_of_subset hH1sub (Finset.mem_sdiff.mp hv1).1
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_union_right R hvG1)
    have hunion_sub : (vertsOf H₁ \ R) ∪ (vertsOf H₂ \ (R ∪ vertsOf G₁)) ⊆ vertsOf H \ R := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_sdiff.mp hv1 with ⟨hva, hvb⟩
        exact Finset.mem_sdiff.mpr ⟨vertsOf_subset_of_subset Finset.inter_subset_left hva, hvb⟩
      · rcases Finset.mem_sdiff.mp hv2 with ⟨hva, hvb⟩
        exact Finset.mem_sdiff.mpr ⟨vertsOf_subset_of_subset Finset.inter_subset_left hva,
          fun hr => hvb (Finset.mem_union_left _ hr)⟩
    have hvcard : (vertsOf H₁ \ R).card + (vertsOf H₂ \ (R ∪ vertsOf G₁)).card ≤
        (vertsOf H \ R).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub
    calc den * H.card ≤ den * (H₁.card + H₂.card) := Nat.mul_le_mul_left den hcard
      _ = den * H₁.card + den * H₂.card := Nat.mul_add ..
      _ ≤ num * (vertsOf H₁ \ R).card + num * (vertsOf H₂ \ (R ∪ vertsOf G₁)).card :=
            Nat.add_le_add hb1 hb2
      _ = num * ((vertsOf H₁ \ R).card + (vertsOf H₂ \ (R ∪ vertsOf G₁)).card) := (Nat.mul_add ..).symm
      _ ≤ num * (vertsOf H \ R).card := Nat.mul_le_mul_left num hvcard
  · -- Part 2: Ordinary `2`-density bound!
    intro H hHsub hVge3
    let H₁ := H ∩ G₁
    let H₂ := H ∩ G₂
    have hH1sub : H₁ ⊆ G₁ := Finset.inter_subset_right
    have hH2sub : H₂ ⊆ G₂ := Finset.inter_subset_right
    have hHcov : H ⊆ H₁ ∪ H₂ := fun e he => by
      rcases Finset.mem_union.mp (hHsub he) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, h⟩)
    have hcard : H.card ≤ H₁.card + H₂.card :=
      (Finset.card_le_card hHcov).trans (Finset.card_union_le H₁ H₂)
    by_cases hH1_empty : H₁ = ∅
    · -- Only `H₂` has edges! Use `h2.2` on `H₂`!
      have hH_le_H2 : H ⊆ H₂ := by
        intro e he
        have := hHcov he; rw [hH1_empty, Finset.empty_union] at this; exact this
      have hH_eq : H = H₂ := Finset.Subset.antisymm hH_le_H2 Finset.inter_subset_left
      rw [hH_eq] at hVge3 ⊢
      exact h2.2 H₂ hH2sub hVge3
    · -- `H₁` is nonempty, so `|vertsOf H₁| ≥ 2` (since every edge of `G₁` has size `2`)!
      obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hH1_empty
      have he0_sub : e₀ ⊆ vertsOf H₁ := fun v hv => mem_vertsOf_iff.mpr ⟨e₀, he₀, hv⟩
      have h2e : e₀.card = 2 := hSimple1 e₀ (hH1sub he₀)
      have hV1_ge2 : 2 ≤ (vertsOf H₁).card := h2e ▸ Finset.card_le_card he0_sub
      -- Bound `den * H₁.card ≤ num * (|vertsOf H₁| - 2) + den` (works for `|vertsOf H₁| = 2` AND `≥ 3`!)
      have hb1 : den * H₁.card ≤ num * ((vertsOf H₁).card - 2) + den := by
        by_cases hV1_ge3 : 3 ≤ (vertsOf H₁).card
        · exact h1.2 H₁ hH1sub hV1_ge3
        · have hV1_eq2 : (vertsOf H₁).card = 2 := by omega
          have hH1_le1 : H₁.card ≤ 1 := by
            have hsub_sing : H₁ ⊆ {e₀} := fun e he => by
              rw [Finset.mem_singleton]
              have hes : e ⊆ vertsOf H₁ := fun v hv => mem_vertsOf_iff.mpr ⟨e, he, hv⟩
              have he2 : e.card = 2 := hSimple1 e (hH1sub he)
              have he_eq := Finset.eq_of_subset_of_card_le hes (by omega)
              have he0_eq := Finset.eq_of_subset_of_card_le he0_sub (by omega)
              exact he_eq.trans he0_eq.symm
            exact (Finset.card_le_card hsub_sing).trans (by simp)
          have : den * H₁.card ≤ den * 1 := Nat.mul_le_mul_left den hH1_le1
          omega
      have hb2 := h2.1 H₂ hH2sub
      -- `vertsOf H₁` and `vertsOf H₂ \ (R ∪ vertsOf G₁)` are disjoint subsets of `vertsOf H`!
      have hdisj : Disjoint (vertsOf H₁) (vertsOf H₂ \ (R ∪ vertsOf G₁)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_union_right R (vertsOf_subset_of_subset hH1sub hv1))
      have hunion_sub : vertsOf H₁ ∪ (vertsOf H₂ \ (R ∪ vertsOf G₁)) ⊆ vertsOf H := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact vertsOf_subset_of_subset Finset.inter_subset_left hv1
        · exact vertsOf_subset_of_subset Finset.inter_subset_left (Finset.mem_sdiff.mp hv2).1
      have hvcard : (vertsOf H₁).card + (vertsOf H₂ \ (R ∪ vertsOf G₁)).card ≤ (vertsOf H).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hunion_sub
      have hVdiff : ((vertsOf H₁).card - 2) + (vertsOf H₂ \ (R ∪ vertsOf G₁)).card ≤
          (vertsOf H).card - 2 := by omega
      calc den * H.card ≤ den * (H₁.card + H₂.card) := Nat.mul_le_mul_left den hcard
        _ = den * H₁.card + den * H₂.card := Nat.mul_add ..
        _ ≤ (num * ((vertsOf H₁).card - 2) + den) +
              num * (vertsOf H₂ \ (R ∪ vertsOf G₁)).card := Nat.add_le_add hb1 hb2
        _ = num * (((vertsOf H₁).card - 2) + (vertsOf H₂ \ (R ∪ vertsOf G₁)).card) + den := by ring
        _ ≤ num * ((vertsOf H).card - 2) + den :=
              Nat.add_le_add_right (Nat.mul_le_mul_left num hVdiff) den

/-- **Star Transformer Rooted Density Bound:**
For any `q ≥ 3`, depth `k ≥ 2`, nonroot subset size `m`, root-to-nonroot line-graph edges `h`,
nonroot cut edges `t`, and exact edge count `2 * e ≤ 2 * q * m + h - t` with disjoint-path
constraint `(k - 1) * (h - t) ≤ m`, the rooted density satisfies
`2 * (k - 1) * e ≤ (2 * q * (k - 1) + 1) * m`, i.e., `e / m ≤ q + 1 / (2(k - 1))`. -/
theorem star_transformer_rooted_bound (q k m e h t : ℕ)
    (hk : 2 ≤ k)
    (he : 2 * e + t ≤ 2 * q * m + h)
    (hpath : (k - 1) * h ≤ (k - 1) * t + m) :
    (2 * (k - 1)) * e ≤ (2 * q * (k - 1) + 1) * m := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h1 : (k - 1) * (2 * e + t) ≤ (k - 1) * (2 * q * m + h) := Nat.mul_le_mul_left (k - 1) he
  have h2 : (k - 1) * (2 * e) + (k - 1) * t ≤ (k - 1) * (2 * q * m) + (k - 1) * h := by
    simpa [Nat.mul_add] using h1
  have h3 : (k - 1) * (2 * e) + (k - 1) * t ≤ (k - 1) * (2 * q * m) + ((k - 1) * t + m) :=
    h2.trans (Nat.add_le_add_left hpath _)
  have h4 : (k - 1) * (2 * e) ≤ (k - 1) * (2 * q * m) + m := by omega
  nlinarith

/-- **Star Transformer Ordinary `2`-Density Bound (At Most One Root):**
For `q ≥ 3`, depth `k ≥ 2`, and a subgraph on `r ≤ 1` roots and `m` nonroots with `n = r + m ≥ 3`,
simple (`2 * e ≤ n * (n - 1)`) and bounded by `(q - 2) * m + r * m` (line-graph degree `≤ 2(q - 2)`
plus at most `1` root neighbor per nonroot), we have `e ≤ q * (n - 2) + 1` (hence also
`≤ (q + 1/(2(k-1))) * (n - 2) + 1`). -/
theorem star_transformer_ordinary_bound_le_one_root (q r m e : ℕ)
    (hq : 3 ≤ q) (hr : r ≤ 1) (hn3 : 3 ≤ r + m)
    (hSimple : 2 * e ≤ (r + m) * (r + m - 1))
    (hDeg : e ≤ (q - 2) * m + r * m) :
    e ≤ q * (r + m - 2) + 1 := by
  by_cases hbig : q ≤ m + r
  · -- `m ≥ q - r`: `(q - 2 + r) * m ≤ q * (r + m - 2) + 1` directly!
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · have hm2 : 2 ≤ m := by omega
      have hq2 : 2 ≤ q := by omega
      simp only [zero_add, zero_mul, add_zero] at hDeg hbig ⊢
      zify [hq2, hm2] at hDeg hbig ⊢
      nlinarith
    · have hm1 : 1 ≤ m := by omega
      have hq2 : 2 ≤ q := by omega
      have h1m : 1 + m - 2 = m - 1 := by omega
      rw [h1m]
      zify [hq2, hm1] at hDeg hbig ⊢
      nlinarith
  · -- `n = r + m ≤ q - 1`: complete-graph bound `2 * e ≤ n * (n - 1) ≤ 2 * (q * (n - 2) + 1)`!
    set n := r + m
    have hn_le : n ≤ q - 1 := by omega
    have h1 : 2 * (n + 1) * (n - 2) + 2 ≤ 2 * q * (n - 2) + 2 := by
      have : n + 1 ≤ q := by omega
      nlinarith
    have h2 : n * (n - 1) ≤ 2 * (n + 1) * (n - 2) + 2 := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      have hsub2 : n = (n - 2) + 2 := by omega
      nlinarith
    have h3 : 2 * e ≤ 2 * (q * (n - 2) + 1) := by linarith
    omega

/-- **Bridge Layer Density Bound (`q ≥ 5`):**
For `q ≥ 5` and `j ≤ q - 2` selected vertices of a `(q - 2)`-clique bridge attached to `4` roots,
the edge count `4 * j + j * (j - 1) / 2` satisfies `2 * (4 * j) + j * (j - 1) ≤ 2 * q * j`,
i.e., rooted density at most `q`. -/
theorem bridge_gadget_density_ge_five (q j : ℕ) (hq : 5 ≤ q) (hj : j ≤ q - 2) :
    8 * j + j * (j - 1) ≤ 2 * q * j := by
  have : j - 1 + 8 ≤ 2 * q := by omega
  nlinarith

/-- **Exact 4-Degeneracy Induction over Finite Simple Edge Sets:**
If every nonempty vertex subset `S ⊆ V` with `|S| ≥ 5` contains a vertex of degree at most `4`
in `G[S]`, then `|G| + 10 ≤ 4 * |V|` whenever `4 ≤ |V|`. -/
theorem four_degenerate_card_bound (G : Finset (Finset V)) (hSimple : IsSimpleEdgeSet G)
    (hDeg4 : ∀ S : Finset V, 5 ≤ S.card →
      ∃ v ∈ S, ((G.filter (fun e => e ⊆ S ∧ v ∈ e)).card) ≤ 4) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → 4 ≤ n →
      (G.filter (fun e => e ⊆ S)).card + 10 ≤ 4 * n := by
  intro n
  induction n with
  | zero => intro S _ h; omega
  | succ n ih =>
    intro S hScard hge4
    by_cases h4 : n + 1 = 4
    · -- Base case `|S| = 4`: a simple graph on `4` vertices has at most `C(4, 2) = 6` edges!
      have hsub : G.filter (fun e => e ⊆ S) ⊆ S.powersetCard 2 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
        exact Finset.mem_powersetCard.mpr ⟨heS, hSimple e heG⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, hScard, h4] at hle
      change (G.filter (fun e => e ⊆ S)).card ≤ 6 at hle
      omega
    · -- Inductive step `|S| = n + 1 ≥ 5`: peel off a vertex `v ∈ S` of degree `≤ 4`!
      obtain ⟨v, hvS, hvdeg⟩ := hDeg4 S (by omega)
      let S' := S.erase v
      have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hvS, hScard]; omega
      have hih := ih S' hS'card (by omega)
      have hcov : G.filter (fun e => e ⊆ S) ⊆
          G.filter (fun e => e ⊆ S') ∪ G.filter (fun e => e ⊆ S ∧ v ∈ e) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
        by_cases hve : v ∈ e
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heG, heS, hve⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, fun u hu =>
            Finset.mem_erase.mpr ⟨fun huv => hve (huv ▸ hu), heS hu⟩⟩)
      have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      omega

/-- **Arbitrarily Tight Upper-Bound Depth Selection:**
For every `q ≥ 3` and every rational/real error `ε > 0`, there exists a star-transformer depth
`k ≥ 2` such that `(q : ℝ) + 1 / (2 * (k - 1)) ≤ q + ε`. -/
theorem upper_density_arbitrarily_close_to_q (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ (q : ℝ) + 1 / (2 * ((k : ℝ) - 1)) ≤ (q : ℝ) + ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * ε))
  refine ⟨m + 2, by omega, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : 1 / (2 * ε) < (m : ℝ) + 1 := by linarith
  have h2 : 1 / (2 * (((m + 2 : ℕ) : ℝ) - 1)) ≤ ε := by
    have hcast : (((m + 2 : ℕ) : ℝ) - 1) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast, div_le_iff₀ (by positivity)]
    have h3 : 1 < 2 * ε * ((m : ℝ) + 1) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp h1
      linarith
    linarith
  linarith

end RootedDensityConcatenation

end DKPAbsorberBarrier.RankAndUpperBound
