module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.RankAndUpperBound
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# Twin Pairing, Trail Decomposition, Weighted Bipartite Rank Engine, and Trail Groups (`q ≥ 4`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes Sections 4.1–4.2 of the paper for every simple edge-connected closed `K_q`-trade
`(T₁, T₂)` on edge set `E` (`q ≥ 4`, `d := q - 1 ≥ 3`):
1. **Unique Twin Pairing:** Pairing every opposite block pair `(A, B) ∈ T₁ × T₂` with
   `|A ∩ B| = d`, leaving `b` residual blocks of each sign (`R₁, R₂`), residual vertex set `X`,
   and `P = |E⁺ \ E⁻| = |E⁻ \ E⁺|` unmatched residual edges per sign, with exact identity
   `2 * |E| = q * (L + d * b)` (`L = d * m`).
2. **Trail Decomposition of Twin Slots:** Partitioning the `L` twin slots into directed cycles
   (length `≥ 2`) and `P` directed paths from `E⁻ \ E⁺` to `E⁺ \ E⁻`, with the exact telescoping
   identity over any abelian group.
3. **Weighted Bipartite Rank Inequality over `RatFunc (ZMod p)` (`p ∣ d`):**
   - **Pure twin-paired bound (`b = 0`, all `q ≥ 4`):** `L + 4 ≥ 2 * |V(E)|`, hence
     `q * |V(E)| ≤ |E| + 2 * q` (also proves extremal purity!).
   - **Mixed trail-group bound (`b > 0`, all `q ≥ 4`):** Partitioning all trails into trail groups
     `g` (each free connected component + each fixed-only trail), proving for EVERY group `g`:
     - Unified rank surplus: `L(g) + 2 ≥ 2 * u(g) + 2 * k(g) + F(g)`,
     - Exact mod-`d` endpoint vector equation in `V → ZMod d`,
     - Total unmarked coverage `|V(E) \ X| ≤ ∑_g u(g)`,
     - Refined singleton bound `2 * L ≥ 4 * |V(E) \ X| + 2 * P + B_*`.
-/

@[expose] public section

namespace DKPAbsorberBarrier.TradeTrailsAndRank

open Finset Matrix RankAndUpperBound

/-! ### Part 1: Finite Graph Component Rank and Spanning-Edge Lemmas -/

section GraphRankHelpers

variable {K : Type*} [Field K]
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Incidence matrix `A : Matrix U I K` of a directed graph with edge endpoints `src, dst : I → U`,
having column `i` equal to `e_{src i} - e_{dst i}`. -/
def dirIncMatrix (src dst : I → U) : Matrix U I K :=
  fun u i => (if src i = u then (1 : K) else 0) - (if dst i = u then 1 else 0)

/-- Undirected adjacency on `U` induced by `(src, dst)`. -/
def dirAdj (src dst : I → U) (u v : U) : Prop :=
  ∃ i : I, (src i = u ∧ dst i = v) ∨ (src i = v ∧ dst i = u)

omit [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I] in
/-- Connectedness relation `Relation.ReflTransGen (dirAdj src dst)` is an equivalence relation. -/
lemma dirAdj_symm (src dst : I → U) {u v : U} (h : dirAdj src dst u v) : dirAdj src dst v u := by
  rcases h with ⟨i, h1 | h2⟩
  · exact ⟨i, Or.inr h1⟩
  · exact ⟨i, Or.inl h2⟩

omit [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I] in
lemma dirReach_symm (src dst : I → U) {u v : U}
    (h : Relation.ReflTransGen (dirAdj src dst) u v) :
    Relation.ReflTransGen (dirAdj src dst) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (dirAdj_symm src dst hstep) ih

/-- Connected component of `u` in `(U, dirAdj src dst)` as a `Finset U`. -/
noncomputable def dirComp (src dst : I → U) (u : U) : Finset U := by
  classical
  exact Finset.univ.filter (fun v => Relation.ReflTransGen (dirAdj src dst) u v)

/-- The finite set of all connected components of `(U, dirAdj src dst)`. -/
noncomputable def dirComps (src dst : I → U) : Finset (Finset U) :=
  Finset.univ.image (dirComp src dst)

omit [Fintype I] [DecidableEq U] [DecidableEq I] in
lemma mem_dirComp_iff (src dst : I → U) (u v : U) :
    v ∈ dirComp src dst u ↔ Relation.ReflTransGen (dirAdj src dst) u v := by
  classical
  simp [dirComp]

omit [Fintype I] [DecidableEq U] [DecidableEq I] in
lemma dirComp_eq_iff (src dst : I → U) (u v : U) :
    dirComp src dst u = dirComp src dst v ↔ Relation.ReflTransGen (dirAdj src dst) u v := by
  constructor
  · intro h
    have : v ∈ dirComp src dst u := h ▸ (mem_dirComp_iff src dst v v).mpr Relation.ReflTransGen.refl
    exact (mem_dirComp_iff src dst u v).mp this
  · intro huv
    ext w
    simp only [mem_dirComp_iff]
    exact ⟨fun huw => (dirReach_symm src dst huv).trans huw, fun hvw => huv.trans hvw⟩

omit [DecidableEq I] in
/-- `ker (Aᵀ)` consists precisely of functions `f : U → K` constant on every connected component
of `(U, dirAdj src dst)`, so `finrank K (ker Aᵀ) = (dirComps src dst).card`, hence
`A.rank + (dirComps src dst).card = Fintype.card U`! -/
lemma rank_dirIncMatrix_add_comps (src dst : I → U) :
    (dirIncMatrix (K := K) src dst).rank + (dirComps src dst).card = Fintype.card U := by
  classical
  let A := dirIncMatrix (K := K) src dst
  have hker_iff : ∀ f : U → K, Aᵀ.mulVec f = 0 ↔ ∀ i : I, f (src i) = f (dst i) := by
    intro f
    constructor
    · intro h i
      have hi := congrFun h i
      simp only [A, dirIncMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply, sub_mul, Finset.sum_sub_distrib] at hi
      have h1 : (∑ u : U, (if src i = u then (1 : K) else 0) * f u) = f (src i) := by
        rw [Finset.sum_eq_single (src i)] <;> simp +contextual [eq_comm]
      have h2 : (∑ u : U, (if dst i = u then (1 : K) else 0) * f u) = f (dst i) := by
        rw [Finset.sum_eq_single (dst i)] <;> simp +contextual [eq_comm]
      rw [h1, h2] at hi
      exact sub_eq_zero.mp hi
    · intro h
      ext i
      simp only [A, dirIncMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ u : U, (if src i = u then (1 : K) else 0) * f u) = f (src i) := by
        rw [Finset.sum_eq_single (src i)] <;> simp +contextual [eq_comm]
      have h2 : (∑ u : U, (if dst i = u then (1 : K) else 0) * f u) = f (dst i) := by
        rw [Finset.sum_eq_single (dst i)] <;> simp +contextual [eq_comm]
      rw [h1, h2, h i, sub_self]
  -- Linear equivalence `(dirComps src dst → K) ≃ₗ[K] ker Aᵀ.mulVecLin`!
  let pull : (dirComps src dst → K) →ₗ[K] LinearMap.ker Aᵀ.mulVecLin :=
    { toFun := fun g =>
        ⟨fun u => g ⟨dirComp src dst u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker_iff]
          intro i
          have hreach : Relation.ReflTransGen (dirAdj src dst) (src i) (dst i) :=
            Relation.ReflTransGen.single ⟨i, Or.inl ⟨rfl, rfl⟩⟩
          have hceq : dirComp src dst (src i) = dirComp src dst (dst i) :=
            (dirComp_eq_iff src dst _ _).mpr hreach
          congr 1; exact Subtype.ext hceq⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_bij : Function.Bijective pull := by
    constructor
    · intro g₁ g₂ heq
      ext ⟨C, hC⟩
      rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
      exact congrFun (congrArg Subtype.val heq) u
    · intro ⟨f, hf⟩
      have hfeq : ∀ i : I, f (src i) = f (dst i) := (hker_iff f).mp (LinearMap.mem_ker.mp hf)
      have hfconst : ∀ u v : U, Relation.ReflTransGen (dirAdj src dst) u v → f u = f v := by
        intro u v h
        induction h with
        | refl => rfl
        | tail _ hstep ih =>
          rw [ih]
          rcases hstep with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hfeq i
          · exact (hfeq i).symm
      -- Pick a representative element in each component `C ∈ dirComps src dst`:
      have hne : ∀ C ∈ dirComps src dst, ∃ u : U, dirComp src dst u = C := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
      let g : dirComps src dst → K := fun C => f (Classical.choose (hne C.1 C.2))
      refine ⟨g, Subtype.ext (funext fun u => ?_)⟩
      dsimp only [pull, LinearMap.coe_mk, AddHom.coe_mk, g]
      have hrep := Classical.choose_spec (hne (dirComp src dst u) (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      exact hfconst _ u ((dirComp_eq_iff src dst _ u).mp hrep)
  have hfin : Module.finrank K (LinearMap.ker Aᵀ.mulVecLin) = (dirComps src dst).card := by
    have h := LinearEquiv.finrank_eq (LinearEquiv.ofBijective pull hpull_bij)
    rw [Module.finrank_pi, Fintype.card_coe] at h
    exact h.symm
  have hRN := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, Module.finrank_pi, hfin] at hRN
  exact hRN

/-- Connected finite graph edge bound: if a set of vertices `C` is connected using edges from a
finite set `Z` (where each `z ∈ Z` links at most two vertices `ep1 z, ep2 z`), then `C.card ≤ Z.card + 1`. -/
lemma connected_card_le_edges_add_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (C : Finset α) (Z : Finset β) (ep1 ep2 : β → α)
    (hConn : ∀ u ∈ C, ∀ v ∈ C, Relation.ReflTransGen
      (fun x y => ∃ z ∈ Z, (ep1 z = x ∧ ep2 z = y) ∨ (ep1 z = y ∧ ep2 z = x)) u v) :
    C.card ≤ Z.card + 1 := by
  -- Induction on `Z` keeping track of the number of reachable components of `C`!
  -- Actually simpler: for any `F ⊆ Z`, let `comp(F)` be the set of equivalence classes of `C` under `F`.
  -- Adding one edge to `F` decreases `|comp(F)|` by at most `1`!
  -- Start with `F = ∅` (`|comp(∅)| = |C|`), end with `F = Z` (`|comp(Z)| ≤ 1`)!
  let adj (F : Finset β) (x y : α) : Prop :=
    ∃ z ∈ F, (ep1 z = x ∧ ep2 z = y) ∨ (ep1 z = y ∧ ep2 z = x)
  have hsymm : ∀ F x y, Relation.ReflTransGen (adj F) x y → Relation.ReflTransGen (adj F) y x := by
    intro F x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rcases hs with ⟨z, hz, h1 | h2⟩; exact ⟨z, hz, Or.inr h1⟩; exact ⟨z, hz, Or.inl h2⟩
  classical
  let compOf (F : Finset β) (u : α) : Finset α := C.filter (fun v => Relation.ReflTransGen (adj F) u v)
  let comps (F : Finset β) : Finset (Finset α) := C.image (compOf F)
  have hstep : ∀ (F : Finset β), C.card ≤ (comps F).card + F.card := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have hinj : Set.InjOn (compOf ∅) ↑C := by
        intro u hu v hv heq
        have hv' : v ∈ compOf ∅ u := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩
        have hr := (Finset.mem_filter.mp hv').2
        cases hr with
        | refl => rfl
        | tail _ hs => rcases hs with ⟨z, hz, _⟩; exact absurd hz (Finset.notMem_empty z)
      rw [Finset.card_empty, add_zero, Finset.card_image_of_injOn hinj]
    | @insert z₀ F' hz₀ ih =>
      rw [Finset.card_insert_of_notMem hz₀]
      -- Show `(comps F').card ≤ (comps (insert z₀ F')).card + 1`!
      -- Every `K ∈ comps F'` either equals some `K' ∈ comps (insert z₀ F')`, OR contains a vertex reachable
      -- from `ep1 z₀` or `ep2 z₀` in `F'`, and ALL such `K` merge into AT MOST TWO classes, which merge into ONE!
      have hmerge : (comps F').card ≤ (comps (insert z₀ F')).card + 1 := by
        -- Map `φ : comps F' → comps (insert z₀ F')` sending `compOf F' u ↦ compOf (insert z₀ F') u`!
        let f : Finset α → Finset α := fun K =>
          if h : ∃ u ∈ C, compOf F' u = K then compOf (insert z₀ F') (Classical.choose h) else ∅
        have hf_eq : ∀ u ∈ C, f (compOf F' u) = compOf (insert z₀ F') u := by
          intro u hu
          have hex : ∃ v ∈ C, compOf F' v = compOf F' u := ⟨u, hu, rfl⟩
          simp only [f, hex, ↓reduceDIte]
          have hspec := Classical.choose_spec hex
          have hrF' : Relation.ReflTransGen (adj F') (Classical.choose hex) u := by
            have : u ∈ compOf F' (Classical.choose hex) := by
              rw [hspec.2]; exact Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
            exact (Finset.mem_filter.mp this).2
          have hrIns : Relation.ReflTransGen (adj (insert z₀ F')) (Classical.choose hex) u :=
            Relation.ReflTransGen.mono (fun _ _ h => by rcases h with ⟨z, hz, hp⟩; exact ⟨z, Finset.mem_insert_of_mem hz, hp⟩) _ _ hrF'
          ext w; simp only [compOf, Finset.mem_filter]
          exact ⟨fun ⟨hw, hr⟩ => ⟨hw, (hsymm _ _ _ hrIns).trans hr⟩, fun ⟨hw, hr⟩ => ⟨hw, hrIns.trans hr⟩⟩
        -- Only `compOf F' (ep1 z₀)` and `compOf F' (ep2 z₀)` can collide under `f`!
        -- Specifically, if `f K₁ = f K₂` and `K₁ ≠ K₂`, then one of `K₁, K₂` equals `compOf F' (ep1 z₀)`
        -- or `compOf F' (ep2 z₀)`! Wait: `compOf F' (ep1 z₀)` is the ONLY class that might merge with `compOf F' (ep2 z₀)`!
        -- Proof: if `Relation.ReflTransGen (adj (insert z₀ F')) u v` and `¬ Relation.ReflTransGen (adj F') u v`,
        -- then `u` is `F'`-reachable from `ep1 z₀` or `ep2 z₀`, AND `v` is `F'`-reachable from `ep1 z₀` or `ep2 z₀`!
        have hcross : ∀ u v, Relation.ReflTransGen (adj (insert z₀ F')) u v →
            Relation.ReflTransGen (adj F') u v ∨
            ((Relation.ReflTransGen (adj F') (ep1 z₀) u ∨ Relation.ReflTransGen (adj F') (ep2 z₀) u) ∧
             (Relation.ReflTransGen (adj F') (ep1 z₀) v ∨ Relation.ReflTransGen (adj F') (ep2 z₀) v)) := by
          intro u v hr
          induction hr with
          | refl => exact Or.inl Relation.ReflTransGen.refl
          | @tail b c _ hbc ih =>
            rcases hbc with ⟨z, hz, hpair⟩
            rcases Finset.mem_insert.mp hz with hzz0 | hzF'
            · subst z
              -- Step uses `z₀`: `b, c ∈ {ep1 z₀, ep2 z₀}`!
              have hb : Relation.ReflTransGen (adj F') (ep1 z₀) b ∨ Relation.ReflTransGen (adj F') (ep2 z₀) b := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl Relation.ReflTransGen.refl
                · exact Or.inr Relation.ReflTransGen.refl
              have hc : Relation.ReflTransGen (adj F') (ep1 z₀) c ∨ Relation.ReflTransGen (adj F') (ep2 z₀) c := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr Relation.ReflTransGen.refl
                · exact Or.inl Relation.ReflTransGen.refl
              rcases ih with ih1 | ⟨ihU, _⟩
              · exact Or.inr ⟨hb.elim (fun h => Or.inl (h.trans (hsymm _ _ _ ih1)))
                  (fun h => Or.inr (h.trans (hsymm _ _ _ ih1))), hc⟩
              · exact Or.inr ⟨ihU, hc⟩
            · -- Step uses `z ∈ F'`!
              have hstepF' : adj F' b c := ⟨z, hzF', hpair⟩
              rcases ih with ih1 | ⟨ihU, ihB⟩
              · exact Or.inl (ih1.tail hstepF')
              · exact Or.inr ⟨ihU, ihB.elim (fun h => Or.inl (h.tail hstepF')) (fun h => Or.inr (h.tail hstepF'))⟩
        -- So `f` is injective on `comps F' \ {compOf F' (ep1 z₀)}`!
        let bad := compOf F' (ep1 z₀)
        have hinj_rest : Set.InjOn f ↑(comps F' \ {bad}) := by
          intro K₁ hK₁ K₂ hK₂ hfeq
          rcases Finset.mem_sdiff.mp hK₁ with ⟨hK₁c, hK₁nb⟩
          rcases Finset.mem_sdiff.mp hK₂ with ⟨hK₂c, hK₂nb⟩
          rcases Finset.mem_image.mp hK₁c with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hK₂c with ⟨u₂, hu₂, rfl⟩
          rw [hf_eq u₁ hu₁, hf_eq u₂ hu₂] at hfeq
          have hrIns : Relation.ReflTransGen (adj (insert z₀ F')) u₁ u₂ := by
            have : u₂ ∈ compOf (insert z₀ F') u₁ := by
              rw [hfeq]; exact Finset.mem_filter.mpr ⟨hu₂, Relation.ReflTransGen.refl⟩
            exact (Finset.mem_filter.mp this).2
          have hnot1 : ∀ u ∈ C, compOf F' u ≠ bad → ¬ Relation.ReflTransGen (adj F') (ep1 z₀) u := by
            intro u hu hne hr
            apply hne; ext w; simp only [compOf, bad, Finset.mem_filter]
            exact ⟨fun ⟨hw, h⟩ => ⟨hw, hr.trans h⟩, fun ⟨hw, h⟩ => ⟨hw, (hsymm _ _ _ hr).trans h⟩⟩
          have hrF' : Relation.ReflTransGen (adj F') u₁ u₂ := by
            rcases hcross u₁ u₂ hrIns with h | ⟨h1, h2⟩
            · exact h
            · have h1b := h1.resolve_left (hnot1 u₁ hu₁ (by simpa using hK₁nb))
              have h2b := h2.resolve_left (hnot1 u₂ hu₂ (by simpa using hK₂nb))
              exact (hsymm _ _ _ h1b).trans h2b
          ext w; simp only [compOf, Finset.mem_filter]
          exact ⟨fun ⟨hw, h⟩ => ⟨hw, (hsymm _ _ _ hrF').trans h⟩, fun ⟨hw, h⟩ => ⟨hw, hrF'.trans h⟩⟩
        have himg_sub : (comps F' \ {bad}).image f ⊆ comps (insert z₀ F') := by
          intro K hK
          rcases Finset.mem_image.mp hK with ⟨K₀, hK₀, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hK₀).1 with ⟨u, hu, rfl⟩
          rw [hf_eq u hu]; exact Finset.mem_image_of_mem _ hu
        have hle1 : (comps F' \ {bad}).card ≤ (comps (insert z₀ F')).card := by
          rw [← Finset.card_image_of_injOn hinj_rest]; exact Finset.card_le_card himg_sub
        have hle2 : (comps F').card ≤ (comps F' \ {bad}).card + 1 := by
          have := Finset.card_sdiff_add_card_inter (comps F') {bad}
          have hi : (comps F' ∩ {bad}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
          omega
        omega
      omega
  have hZ := hstep Z
  by_cases hCempty : C = ∅
  · rw [hCempty]; simp
  · obtain ⟨u₀, hu₀⟩ := Finset.ne_empty_iff_nonempty.mp hCempty
    have hcomps1 : (comps Z).card ≤ 1 := by
      have hsub : comps Z ⊆ {compOf Z u₀} := by
        intro K hK
        rcases Finset.mem_image.mp hK with ⟨u, hu, rfl⟩
        rw [Finset.mem_singleton]
        ext w; simp only [compOf, Finset.mem_filter]
        exact ⟨fun ⟨hw, h⟩ => ⟨hw, (hConn u₀ hu₀ u hu).trans h⟩,
               fun ⟨hw, h⟩ => ⟨hw, (hConn u hu u₀ hu₀).trans h⟩⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    omega

end GraphRankHelpers

/-! ### Part 2: Infinite Field of Characteristic `p` via `RatFunc (ZMod p)` -/

section CharPField

/-- For any prime `p`, `RatFunc (ZMod p)` has characteristic `p`, so every `d` divisible by `p`
casts to `0` in `RatFunc (ZMod p)`, and `n ↦ (RatFunc.X : RatFunc (ZMod p)) ^ n` is injective! -/
lemma ratFunc_zmod_natCast_eq_zero {p d : ℕ} [Fact p.Prime] (hpd : p ∣ d) :
    ((d : ℕ) : RatFunc (ZMod p)) = 0 := by
  have h0 : ((d : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
  have h1 : ((d : ℕ) : RatFunc (ZMod p)) = RatFunc.C ((d : ℕ) : ZMod p) := by simp
  rw [h1, h0, map_zero]

lemma ratFunc_X_pow_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (fun n : ℕ => (RatFunc.X : RatFunc (ZMod p)) ^ n) := by
  intro m n hmn
  have hpoly : (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) (Polynomial.X ^ m) =
      (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) (Polynomial.X ^ n) := by
    simpa only [map_pow, RatFunc.algebraMap_X] using hmn
  have hX : (Polynomial.X : Polynomial (ZMod p)) ^ m = Polynomial.X ^ n :=
    IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)) hpoly
  have hdeg := congrArg Polynomial.natDegree hX
  simpa [Polynomial.natDegree_X_pow] using hdeg

end CharPField

/-! ### Part 3: Twin Pairing, Residual Structure, Trails, and Trail Groups -/

section ClosedTradeStructure

variable {V : Type*} [DecidableEq V]

/-- Packaged twin-pair and trail-group structure of a simple edge-connected closed `K_q`-trade
`(T₁, T₂)` on edge set `E` (`q ≥ 4`, `d = q - 1`). -/
structure TradeData (q : ℕ) (E T₁ T₂ : Finset (Finset V)) where
  hq : 4 ≤ q
  hT₁ : IsKqDecomp q E T₁
  hT₂ : IsKqDecomp q E T₂
  hdisj : Disjoint T₁ T₂
  hconn : IsEdgeConnected T₁ T₂
  hne : T₁.Nonempty

namespace TradeData

/-- Degree parameter `d := q - 1 ≥ 3`. -/
def d {q : ℕ} {E T₁ T₂ : Finset (Finset V)} (_ : TradeData q E T₁ T₂) : ℕ := q - 1

/-- Set of all twin pairs `(A, B) ∈ T₁ × T₂` with `|A ∩ B| = q - 1`. -/
def twinPairs {q : ℕ} {E T₁ T₂ : Finset (Finset V)} (_ : TradeData q E T₁ T₂) :
    Finset (Finset V × Finset V) :=
  (T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)

variable {q : ℕ} {E T₁ T₂ : Finset (Finset V)} (td : TradeData q E T₁ T₂)

lemma hd_ge3 : 3 ≤ td.d := by have := td.hq; unfold d; omega

/-- Uniqueness of twin partner on both sides (simplicity + `q ≥ 4`). -/
lemma twin_partner_unique_left {A B₁ B₂ : Finset V}
    (h1 : (A, B₁) ∈ td.twinPairs) (h2 : (A, B₂) ∈ td.twinPairs) : B₁ = B₂ := by
  rcases Finset.mem_filter.mp h1 with ⟨hAB1, hc1⟩
  rcases Finset.mem_filter.mp h2 with ⟨hAB2, hc2⟩
  dsimp only at hc1 hc2
  rcases Finset.mem_product.mp hAB1 with ⟨hAT1, hB1T2⟩
  rcases Finset.mem_product.mp hAB2 with ⟨_, hB2T2⟩
  by_contra hne
  have hAcard : A.card = q := td.hT₁.1 A hAT1
  have hu : ((A ∩ B₁) ∪ (A ∩ B₂)).card ≤ q :=
    (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans hAcard.le
  have hi := Finset.card_union_add_card_inter (A ∩ B₁) (A ∩ B₂)
  have h2le : 2 ≤ ((A ∩ B₁) ∩ (A ∩ B₂)).card := by have := td.hq; omega
  obtain ⟨u, hu1, v, hv1, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < ((A ∩ B₁) ∩ (A ∩ B₂)).card)
  have huB1 : u ∈ B₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hu1).1).2
  have huB2 : u ∈ B₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hu1).2).2
  have hvB1 : v ∈ B₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hv1).1).2
  have hvB2 : v ∈ B₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hv1).2).2
  exact Finset.disjoint_left.mp (td.hT₂.2.2 B₁ hB1T2 B₂ hB2T2 hne)
    (pair_mem_cliqueEdges_iff.mpr ⟨huB1, hvB1, huv⟩)
    (pair_mem_cliqueEdges_iff.mpr ⟨huB2, hvB2, huv⟩)

lemma twin_partner_unique_right {A₁ A₂ B : Finset V}
    (h1 : (A₁, B) ∈ td.twinPairs) (h2 : (A₂, B) ∈ td.twinPairs) : A₁ = A₂ := by
  rcases Finset.mem_filter.mp h1 with ⟨hAB1, hc1⟩
  rcases Finset.mem_filter.mp h2 with ⟨hAB2, hc2⟩
  dsimp only at hc1 hc2
  rcases Finset.mem_product.mp hAB1 with ⟨hA1T1, hBT2⟩
  rcases Finset.mem_product.mp hAB2 with ⟨hA2T1, _⟩
  by_contra hne
  have hBcard : B.card = q := td.hT₂.1 B hBT2
  have hu : ((A₁ ∩ B) ∪ (A₂ ∩ B)).card ≤ q :=
    (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans hBcard.le
  have hi := Finset.card_union_add_card_inter (A₁ ∩ B) (A₂ ∩ B)
  have h2le : 2 ≤ ((A₁ ∩ B) ∩ (A₂ ∩ B)).card := by have := td.hq; omega
  obtain ⟨u, hu1, v, hv1, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < ((A₁ ∩ B) ∩ (A₂ ∩ B)).card)
  have huA1 : u ∈ A₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hu1).1).1
  have huA2 : u ∈ A₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hu1).2).1
  have hvA1 : v ∈ A₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hv1).1).1
  have hvA2 : v ∈ A₂ := (Finset.mem_inter.mp (Finset.mem_inter.mp hv1).2).1
  exact Finset.disjoint_left.mp (td.hT₁.2.2 A₁ hA1T1 A₂ hA2T1 hne)
    (pair_mem_cliqueEdges_iff.mpr ⟨huA1, hvA1, huv⟩)
    (pair_mem_cliqueEdges_iff.mpr ⟨huA2, hvA2, huv⟩)

/-- Shared `(q - 1)`-body of a twin pair `t = (A, B)`. -/
def body (t : Finset V × Finset V) : Finset V := t.1 ∩ t.2

lemma body_card {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) : (body t).card = q - 1 :=
  (Finset.mem_filter.mp ht).2

lemma twin_sdiff_card_pos {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    (t.1 \ body t).card = 1 := by
  rcases Finset.mem_filter.mp ht with ⟨hmem, hc⟩
  have h1 : t.1.card = q := td.hT₁.1 t.1 (Finset.mem_product.mp hmem).1
  rw [body, Finset.card_sdiff_of_subset Finset.inter_subset_left, h1, hc]; have := td.hq; omega

lemma twin_sdiff_card_neg {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    (t.2 \ body t).card = 1 := by
  rcases Finset.mem_filter.mp ht with ⟨hmem, hc⟩
  have h2 : t.2.card = q := td.hT₂.1 t.2 (Finset.mem_product.mp hmem).2
  rw [body, Finset.card_sdiff_of_subset Finset.inter_subset_right, h2, hc]; have := td.hq; omega

/-- Positive and negative apices of a twin pair `t ∈ td.twinPairs` (arbitrary default outside `twinPairs`). -/
noncomputable def apexPos (t : Finset V × Finset V) : V :=
  if h : (t.1 \ body t).Nonempty then Classical.choose h
  else Classical.choose (Finset.card_pos.mp (by have := td.hT₁.1 _ td.hne.choose_spec; have := td.hq; omega : 0 < td.hne.choose.card))

noncomputable def apexNeg (t : Finset V × Finset V) : V :=
  if h : (t.2 \ body t).Nonempty then Classical.choose h
  else Classical.choose (Finset.card_pos.mp (by have := td.hT₁.1 _ td.hne.choose_spec; have := td.hq; omega : 0 < td.hne.choose.card))

lemma apexPos_spec {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    t.1 \ body t = {td.apexPos t} ∧ td.apexPos t ∈ t.1 ∧ td.apexPos t ∉ body t ∧
    t.1 = insert (td.apexPos t) (body t) := by
  have hcard := td.twin_sdiff_card_pos ht
  have hne : (t.1 \ body t).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : td.apexPos t ∈ t.1 \ body t := by
    simp only [apexPos, hne, ↓reduceDIte]; exact Classical.choose_spec hne
  have heq : t.1 \ body t = {td.apexPos t} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by rw [hcard]; simp)).symm
  rcases Finset.mem_sdiff.mp hmem with ⟨h1, hnot⟩
  refine ⟨heq, h1, hnot, ?_⟩
  rw [← Finset.singleton_union, ← heq, body, Finset.sdiff_union_of_subset Finset.inter_subset_left]

lemma apexNeg_spec {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    t.2 \ body t = {td.apexNeg t} ∧ td.apexNeg t ∈ t.2 ∧ td.apexNeg t ∉ body t ∧
    t.2 = insert (td.apexNeg t) (body t) := by
  have hcard := td.twin_sdiff_card_neg ht
  have hne : (t.2 \ body t).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : td.apexNeg t ∈ t.2 \ body t := by
    simp only [apexNeg, hne, ↓reduceDIte]; exact Classical.choose_spec hne
  have heq : t.2 \ body t = {td.apexNeg t} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by rw [hcard]; simp)).symm
  rcases Finset.mem_sdiff.mp hmem with ⟨h2, hnot⟩
  refine ⟨heq, h2, hnot, ?_⟩
  rw [← Finset.singleton_union, ← heq, body, Finset.sdiff_union_of_subset Finset.inter_subset_right]

lemma apexPos_ne_apexNeg {t : Finset V × Finset V} (ht : t ∈ td.twinPairs) :
    td.apexPos t ≠ td.apexNeg t := by
  intro heq
  have h1 := (td.apexPos_spec ht).2.2.2
  have h2 := (td.apexNeg_spec ht).2.2.2
  have ht12 : t.1 = t.2 := by rw [h1, h2, heq]
  rcases Finset.mem_product.mp (Finset.mem_filter.mp ht).1 with ⟨ht1, ht2⟩
  exact Finset.disjoint_left.mp td.hdisj ht1 (ht12 ▸ ht2)

/-- Residual blocks `R₁, R₂`, residual vertex set `X`, residual edge sets `Epos, Eneg`,
and unmatched residual edge sets `Estart = Eneg \ Epos`, `Eend = Epos \ Eneg`. -/
def R₁ : Finset (Finset V) := T₁ \ td.twinPairs.image Prod.fst
def R₂ : Finset (Finset V) := T₂ \ td.twinPairs.image Prod.snd
def X : Finset V := (td.R₁ ∪ td.R₂).biUnion id
def Epos : Finset (Finset V) := td.R₁.biUnion cliqueEdges
def Eneg : Finset (Finset V) := td.R₂.biUnion cliqueEdges
def Estart : Finset (Finset V) := td.Eneg \ td.Epos
def Eend : Finset (Finset V) := td.Epos \ td.Eneg
def b : ℕ := td.R₁.card
def m : ℕ := td.twinPairs.card
def L : ℕ := td.d * td.m
def P : ℕ := td.Estart.card

private lemma decomp_edge_card {q : ℕ} {E B : Finset (Finset V)} (h : IsKqDecomp q E B) :
    E.card = B.card * q.choose 2 := by
  rw [← h.2.1, Finset.card_biUnion (fun A hA B' hB' hne => h.2.2 A hA B' hB' hne)]
  calc ∑ Q ∈ B, (cliqueEdges Q).card
      = ∑ _Q ∈ B, q.choose 2 := Finset.sum_congr rfl fun Q hQ => by
          rw [cliqueEdges, Finset.card_powersetCard, h.1 Q hQ]
    _ = B.card * q.choose 2 := by simp

include td in
lemma card_T₁_eq_T₂ : T₁.card = T₂.card := by
  have h1 := decomp_edge_card td.hT₁
  have h2 := decomp_edge_card td.hT₂
  have hch : 0 < q.choose 2 := by
    rw [Nat.choose_two_right]; have h1 : 3 ≤ q - 1 := by have := td.hq; omega
    exact Nat.div_pos (by have := td.hq; nlinarith) (by decide)
  exact Nat.eq_of_mul_eq_mul_right hch (h1.symm.trans h2)

lemma card_R₂_eq_b : td.R₂.card = td.b := by
  have hsub1 : td.twinPairs.image Prod.fst ⊆ T₁ := fun A hA => by
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hsub2 : td.twinPairs.image Prod.snd ⊆ T₂ := fun B hB => by
    rcases Finset.mem_image.mp hB with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hinj1 : Set.InjOn (Prod.fst : Finset V × Finset V → Finset V) ↑td.twinPairs := by
    rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq; dsimp only at heq; subst heq
    exact Prod.ext rfl (td.twin_partner_unique_left h1 h2)
  have hinj2 : Set.InjOn (Prod.snd : Finset V × Finset V → Finset V) ↑td.twinPairs := by
    rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq; dsimp only at heq; subst heq
    exact Prod.ext (td.twin_partner_unique_right h1 h2) rfl
  have hc1 : td.R₁.card = T₁.card - td.twinPairs.card := by
    rw [R₁, Finset.card_sdiff_of_subset hsub1, Finset.card_image_of_injOn hinj1]
  have hc2 : td.R₂.card = T₂.card - td.twinPairs.card := by
    rw [R₂, Finset.card_sdiff_of_subset hsub2, Finset.card_image_of_injOn hinj2]
  rw [b, hc1, hc2, td.card_T₁_eq_T₂]

lemma card_T₁_eq_m_add_b : T₁.card = td.m + td.b := by
  have hsub1 : td.twinPairs.image Prod.fst ⊆ T₁ := fun A hA => by
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hinj1 : Set.InjOn (Prod.fst : Finset V × Finset V → Finset V) ↑td.twinPairs := by
    rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq; dsimp only at heq; subst heq
    exact Prod.ext rfl (td.twin_partner_unique_left h1 h2)
  have h1 := Finset.card_sdiff_add_card_eq_card hsub1
  rw [Finset.card_image_of_injOn hinj1] at h1
  change td.b + td.m = T₁.card at h1
  omega

/-- Exact edge-count identity `2 * E.card = q * (L + d * b)` (Eq. 9 in the paper). -/
lemma two_mul_edge_card : 2 * E.card = q * (td.L + td.d * td.b) := by
  have h1 := decomp_edge_card td.hT₁
  rw [td.card_T₁_eq_m_add_b, Nat.choose_two_right] at h1
  have heven : 2 ∣ q * (q - 1) := Nat.even_mul_pred_self q |>.two_dvd
  have h2 : 2 * E.card = (td.m + td.b) * (q * (q - 1)) := by
    rw [h1]
    calc 2 * ((td.m + td.b) * (q * (q - 1) / 2))
        = (td.m + td.b) * (2 * (q * (q - 1) / 2)) := by ring
      _ = (td.m + td.b) * (q * (q - 1)) := by rw [Nat.mul_div_cancel' heven]
  rw [h2, L, d]; ring

lemma card_Epos_eq_Eneg : td.Epos.card = td.Eneg.card := by
  have h1 : td.Epos.card = td.b * q.choose 2 := by
    rw [Epos, Finset.card_biUnion]
    · calc ∑ Q ∈ td.R₁, (cliqueEdges Q).card
          = ∑ _Q ∈ td.R₁, q.choose 2 := Finset.sum_congr rfl fun Q hQ => by
              rw [cliqueEdges, Finset.card_powersetCard, td.hT₁.1 Q (Finset.mem_sdiff.mp hQ).1]
        _ = td.b * q.choose 2 := by simp [b]
    · intro A hA B hB hne
      exact td.hT₁.2.2 A (Finset.mem_sdiff.mp hA).1 B (Finset.mem_sdiff.mp hB).1 hne
  have h2 : td.Eneg.card = td.b * q.choose 2 := by
    rw [Eneg, Finset.card_biUnion]
    · calc ∑ Q ∈ td.R₂, (cliqueEdges Q).card
          = ∑ _Q ∈ td.R₂, q.choose 2 := Finset.sum_congr rfl fun Q hQ => by
              rw [cliqueEdges, Finset.card_powersetCard, td.hT₂.1 Q (Finset.mem_sdiff.mp hQ).1]
        _ = td.R₂.card * q.choose 2 := by simp
        _ = td.b * q.choose 2 := by rw [td.card_R₂_eq_b]
    · intro A hA B hB hne
      exact td.hT₂.2.2 A (Finset.mem_sdiff.mp hA).1 B (Finset.mem_sdiff.mp hB).1 hne
  rw [h1, h2]

lemma card_Eend_eq_P : td.Eend.card = td.P := by
  have h1 := Finset.card_sdiff_add_card_inter td.Eneg td.Epos
  have h2 := Finset.card_sdiff_add_card_inter td.Epos td.Eneg
  rw [Finset.inter_comm] at h2
  have h3 := td.card_Epos_eq_Eneg
  change td.P + (td.Eneg ∩ td.Epos).card = td.Eneg.card at h1
  change td.Eend.card + (td.Eneg ∩ td.Epos).card = td.Epos.card at h2
  omega

/-! #### Twin Slots and Moving Edges -/

/-- All `L = d * m` twin slots `(t, w)` with `t ∈ twinPairs` and `w ∈ body t`. -/
def slots : Finset ((Finset V × Finset V) × V) :=
  td.twinPairs.biUnion (fun t => (body t).image (fun w => (t, w)))

lemma mem_slots_iff {s : (Finset V × Finset V) × V} :
    s ∈ td.slots ↔ s.1 ∈ td.twinPairs ∧ s.2 ∈ body s.1 := by
  simp only [slots, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, w, hw, rfl⟩; exact ⟨ht, hw⟩
  · rintro ⟨ht, hw⟩; exact ⟨s.1, ht, s.2, hw, Prod.eta s⟩

lemma slots_card : td.slots.card = td.L := by
  rw [slots, Finset.card_biUnion]
  · calc ∑ t ∈ td.twinPairs, ((body t).image (fun w => (t, w))).card
        = ∑ _t ∈ td.twinPairs, td.d := Finset.sum_congr rfl fun t ht => by
            rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), td.body_card ht, d]
      _ = td.L := by simp [L, m, mul_comm]
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro s h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm

/-- Moving edges of a twin slot `s = (t, w)`: `inEdge s = {apexPos t, w}`, `outEdge s = {apexNeg t, w}`. -/
noncomputable def inEdge (s : (Finset V × Finset V) × V) : Finset V := {td.apexPos s.1, s.2}
noncomputable def outEdge (s : (Finset V × Finset V) × V) : Finset V := {td.apexNeg s.1, s.2}

lemma inEdge_mem_pos {s : (Finset V × Finset V) × V} (hs : s ∈ td.slots) :
    td.inEdge s ∈ cliqueEdges s.1.1 := by
  rcases td.mem_slots_iff.mp hs with ⟨ht, hw⟩
  have hsp := td.apexPos_spec ht
  have hne : td.apexPos s.1 ≠ s.2 := fun h => hsp.2.2.1 (h ▸ hw)
  exact pair_mem_cliqueEdges_iff.mpr ⟨hsp.2.1, Finset.inter_subset_left hw, hne⟩

lemma outEdge_mem_neg {s : (Finset V × Finset V) × V} (hs : s ∈ td.slots) :
    td.outEdge s ∈ cliqueEdges s.1.2 := by
  rcases td.mem_slots_iff.mp hs with ⟨ht, hw⟩
  have hsp := td.apexNeg_spec ht
  have hne : td.apexNeg s.1 ≠ s.2 := fun h => hsp.2.2.1 (h ▸ hw)
  exact pair_mem_cliqueEdges_iff.mpr ⟨hsp.2.1, Finset.inter_subset_right hw, hne⟩

lemma inEdge_mem_E {s : (Finset V × Finset V) × V} (hs : s ∈ td.slots) :
    td.inEdge s ∈ E := by
  rcases td.mem_slots_iff.mp hs with ⟨ht, _⟩
  exact td.hT₁.2.1.subset (Finset.mem_biUnion.mpr ⟨s.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1, td.inEdge_mem_pos hs⟩)

lemma outEdge_mem_E {s : (Finset V × Finset V) × V} (hs : s ∈ td.slots) :
    td.outEdge s ∈ E := by
  rcases td.mem_slots_iff.mp hs with ⟨ht, _⟩
  exact td.hT₂.2.1.subset (Finset.mem_biUnion.mpr ⟨s.1.2, (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2, td.outEdge_mem_neg hs⟩)

lemma inEdge_ne_outEdge {s : (Finset V × Finset V) × V} (hs : s ∈ td.slots) :
    td.inEdge s ≠ td.outEdge s := by
  rcases td.mem_slots_iff.mp hs with ⟨ht, hw⟩
  intro heq
  have hmem : td.apexPos s.1 ∈ td.outEdge s := heq ▸ (by simp [inEdge] : td.apexPos s.1 ∈ td.inEdge s)
  simp only [outEdge, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · exact td.apexPos_ne_apexNeg ht h1
  · exact (td.apexPos_spec ht).2.2.1 (h2 ▸ hw)

lemma inEdge_injOn : Set.InjOn td.inEdge ↑td.slots := by
  intro s₁ h1 s₂ h2 heq
  rcases td.mem_slots_iff.mp h1 with ⟨ht1, hw1⟩
  rcases td.mem_slots_iff.mp h2 with ⟨ht2, hw2⟩
  have h1T1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).1
  have h2T1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht2).1).1
  have hAeq : s₁.1.1 = s₂.1.1 := by
    by_contra hne
    exact Finset.disjoint_left.mp (td.hT₁.2.2 _ h1T1 _ h2T1 hne)
      (td.inEdge_mem_pos h1) (heq ▸ td.inEdge_mem_pos h2)
  have hteq : s₁.1 = s₂.1 := Prod.ext hAeq (td.twin_partner_unique_left ht1 (hAeq ▸ ht2))
  have hweq : s₁.2 = s₂.2 := by
    dsimp only [inEdge] at heq
    rw [hteq] at heq
    have hmem : s₁.2 ∈ ({td.apexPos s₂.1, s₂.2} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left fun h => (td.apexPos_spec ht2).2.2.1 (h ▸ (hteq ▸ hw1))
  exact Prod.ext hteq hweq

lemma outEdge_injOn : Set.InjOn td.outEdge ↑td.slots := by
  intro s₁ h1 s₂ h2 heq
  rcases td.mem_slots_iff.mp h1 with ⟨ht1, hw1⟩
  rcases td.mem_slots_iff.mp h2 with ⟨ht2, hw2⟩
  have h1T2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).2
  have h2T2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht2).1).2
  have hBeq : s₁.1.2 = s₂.1.2 := by
    by_contra hne
    exact Finset.disjoint_left.mp (td.hT₂.2.2 _ h1T2 _ h2T2 hne)
      (td.outEdge_mem_neg h1) (heq ▸ td.outEdge_mem_neg h2)
  have hteq : s₁.1 = s₂.1 := Prod.ext (td.twin_partner_unique_right ht1 (hBeq ▸ ht2)) hBeq
  have hweq : s₁.2 = s₂.2 := by
    dsimp only [outEdge] at heq
    rw [hteq] at heq
    have hmem : s₁.2 ∈ ({td.apexNeg s₂.1, s₂.2} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left fun h => (td.apexNeg_spec ht2).2.2.1 (h ▸ (hteq ▸ hw1))
  exact Prod.ext hteq hweq

/-- Exact characterization of the edge-set differences `inEdge(Slots) \ outEdge(Slots) = Estart`
and `outEdge(Slots) \ inEdge(Slots) = Eend`! -/
lemma inEdge_sdiff_outEdge : td.slots.image td.inEdge \ td.slots.image td.outEdge = td.Estart := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_image, Estart]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hnotOut⟩
    rcases td.mem_slots_iff.mp hs with ⟨ht, hw⟩
    have h1T1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    have hnotEpos : td.inEdge s ∉ td.Epos := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨A, hAR1, heA⟩
      have hAT1 := (Finset.mem_sdiff.mp hAR1).1
      have hAeq : A = s.1.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (td.hT₁.2.2 A hAT1 _ h1T1 hne) heA (td.inEdge_mem_pos hs)
      exact (Finset.mem_sdiff.mp hAR1).2 (Finset.mem_image.mpr ⟨s.1, ht, hAeq.symm⟩)
    -- `inEdge s ∈ E`, so it lies in `cliqueEdges B` for some `B ∈ T₂`!
    have heE : td.inEdge s ∈ T₂.biUnion cliqueEdges := td.hT₂.2.1.symm ▸ td.inEdge_mem_E hs
    rcases Finset.mem_biUnion.mp heE with ⟨B, hBT2, heB⟩
    refine ⟨?_, hnotEpos⟩
    by_contra hnotEneg
    have hBtwin : B ∈ td.twinPairs.image Prod.snd := by
      by_contra hnot
      exact hnotEneg (Finset.mem_biUnion.mpr ⟨B, Finset.mem_sdiff.mpr ⟨hBT2, hnot⟩, heB⟩)
    rcases Finset.mem_image.mp hBtwin with ⟨t', ht', rfl⟩
    -- Cannot be internal to `body t'` (else it lies in `t'.1`, forcing `t'.1 = s.1.1`, `t' = s.1`, impossible)!
    have hsub := (mem_cliqueEdges_iff.mp heB).1
    have hnotBody : ¬ (td.inEdge s ⊆ body t') := by
      intro hsb
      have heT'1 : td.inEdge s ∈ cliqueEdges t'.1 :=
        mem_cliqueEdges_iff.mpr ⟨hsb.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp heB).2⟩
      have ht'1T1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht').1).1
      have hAeq : t'.1 = s.1.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (td.hT₁.2.2 _ ht'1T1 _ h1T1 hne) heT'1 (td.inEdge_mem_pos hs)
      have hteq : t' = s.1 := Prod.ext hAeq (td.twin_partner_unique_left ht' (hAeq ▸ ht))
      subst hteq
      exact (td.apexPos_spec ht).2.2.1 (hsb (Finset.mem_insert_self (td.apexPos s.1) {s.2}))
    -- So `apexNeg t' ∈ inEdge s`, meaning `inEdge s = outEdge (t', w')` for some `w' ∈ body t'`!
    have hsp' := td.apexNeg_spec ht'
    obtain ⟨x, hxe, hxnot⟩ := Finset.not_subset.mp hnotBody
    have hx_eq : x = td.apexNeg t' := by
      have hx2 : x ∈ t'.2 := hsub hxe
      rw [hsp'.2.2.2, Finset.mem_insert] at hx2
      exact hx2.resolve_right hxnot
    subst hx_eq
    obtain ⟨a, b', hab', heq⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp heB).2
    have ha_or_b : td.apexNeg t' = a ∨ td.apexNeg t' = b' := by
      have : td.apexNeg t' ∈ ({a, b'} : Finset V) := heq ▸ hxe
      simpa using this
    rcases ha_or_b with rfl | rfl
    · have hb'B : b' ∈ body t' := by
        have hb'2 : b' ∈ t'.2 := hsub (heq ▸ by simp)
        rw [hsp'.2.2.2, Finset.mem_insert] at hb'2
        exact hb'2.resolve_left hab'.symm
      exact hnotOut ⟨(t', b'), td.mem_slots_iff.mpr ⟨ht', hb'B⟩, heq.symm⟩
    · have haB : a ∈ body t' := by
        have ha2 : a ∈ t'.2 := hsub (heq ▸ by simp)
        rw [hsp'.2.2.2, Finset.mem_insert] at ha2
        exact ha2.resolve_left hab'
      exact hnotOut ⟨(t', a), td.mem_slots_iff.mpr ⟨ht', haB⟩, (heq.trans (Finset.pair_comm _ _)).symm⟩
  · rintro ⟨heNeg, hnotPos⟩
    rcases Finset.mem_biUnion.mp heNeg with ⟨B, hBR2, heB⟩
    have hBT2 := (Finset.mem_sdiff.mp hBR2).1
    have heE : e ∈ E := by rw [← td.hT₂.2.1]; exact Finset.mem_biUnion.mpr ⟨B, hBT2, heB⟩
    have hnotOut : ¬ ∃ s ∈ td.slots, td.outEdge s = e := by
      rintro ⟨s, hs, rfl⟩
      rcases td.mem_slots_iff.mp hs with ⟨ht, _⟩
      have h2T2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
      have hBeq : B = s.1.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (td.hT₂.2.2 B hBT2 _ h2T2 hne) heB (td.outEdge_mem_neg hs)
      exact (Finset.mem_sdiff.mp hBR2).2 (Finset.mem_image.mpr ⟨s.1, ht, hBeq.symm⟩)
    -- `e ∈ E` lies in `cliqueEdges A` for some `A ∈ T₁`, which CANNOT be in `R₁` (since `e ∉ Epos`), so `A = t.1`!
    rw [← td.hT₁.2.1] at heE
    rcases Finset.mem_biUnion.mp heE with ⟨A, hAT1, heA⟩
    have hAtwin : A ∈ td.twinPairs.image Prod.fst := by
      by_contra hnot
      exact hnotPos (Finset.mem_biUnion.mpr ⟨A, Finset.mem_sdiff.mpr ⟨hAT1, hnot⟩, heA⟩)
    rcases Finset.mem_image.mp hAtwin with ⟨t, ht, rfl⟩
    have hnotBody : ¬ (e ⊆ body t) := by
      intro hsb
      have heT2 : e ∈ cliqueEdges t.2 :=
        mem_cliqueEdges_iff.mpr ⟨hsb.trans Finset.inter_subset_right, (mem_cliqueEdges_iff.mp heA).2⟩
      have h2T2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
      have hBeq : B = t.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (td.hT₂.2.2 B hBT2 _ h2T2 hne) heB heT2
      exact (Finset.mem_sdiff.mp hBR2).2 (Finset.mem_image.mpr ⟨t, ht, hBeq.symm⟩)
    have hsp := td.apexPos_spec ht
    have hsub := (mem_cliqueEdges_iff.mp heA).1
    obtain ⟨x, hxe, hxnot⟩ := Finset.not_subset.mp hnotBody
    have hx_eq : x = td.apexPos t := by
      have hx1 : x ∈ t.1 := hsub hxe
      rw [hsp.2.2.2, Finset.mem_insert] at hx1
      exact hx1.resolve_right hxnot
    subst hx_eq
    obtain ⟨a, b', hab', rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp heA).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
    refine ⟨?_, hnotOut⟩
    rcases hxe with rfl | rfl
    · have hb'B : b' ∈ body t := by
        have hb'1 : b' ∈ t.1 := hsub (by simp)
        rw [hsp.2.2.2, Finset.mem_insert] at hb'1
        exact hb'1.resolve_left hab'.symm
      exact ⟨(t, b'), td.mem_slots_iff.mpr ⟨ht, hb'B⟩, rfl⟩
    · have haB : a ∈ body t := by
        have ha1 : a ∈ t.1 := hsub (by simp)
        rw [hsp.2.2.2, Finset.mem_insert] at ha1
        exact ha1.resolve_left hab'
      exact ⟨(t, a), td.mem_slots_iff.mpr ⟨ht, haB⟩, Finset.pair_comm _ _⟩

lemma outEdge_sdiff_inEdge : td.slots.image td.outEdge \ td.slots.image td.inEdge = td.Eend := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_image, Eend]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hnotIn⟩
    rcases td.mem_slots_iff.mp hs with ⟨ht, _⟩
    have h2T2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    have hnotEneg : td.outEdge s ∉ td.Eneg := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨B, hBR2, heB⟩
      have hBT2 := (Finset.mem_sdiff.mp hBR2).1
      have hBeq : B = s.1.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (td.hT₂.2.2 B hBT2 _ h2T2 hne) heB (td.outEdge_mem_neg hs)
      exact (Finset.mem_sdiff.mp hBR2).2 (Finset.mem_image.mpr ⟨s.1, ht, hBeq.symm⟩)
    have heE : td.outEdge s ∈ T₁.biUnion cliqueEdges := td.hT₁.2.1.symm ▸ td.outEdge_mem_E hs
    rcases Finset.mem_biUnion.mp heE with ⟨A, hAT1, heA⟩
    refine ⟨?_, hnotEneg⟩
    by_contra hnotEpos
    have hAtwin : A ∈ td.twinPairs.image Prod.fst := by
      by_contra hnot
      exact hnotEpos (Finset.mem_biUnion.mpr ⟨A, Finset.mem_sdiff.mpr ⟨hAT1, hnot⟩, heA⟩)
    rcases Finset.mem_image.mp hAtwin with ⟨t', ht', rfl⟩
    have hsub := (mem_cliqueEdges_iff.mp heA).1
    have hnotBody : ¬ (td.outEdge s ⊆ body t') := by
      intro hsb
      have heT'2 : td.outEdge s ∈ cliqueEdges t'.2 :=
        mem_cliqueEdges_iff.mpr ⟨hsb.trans Finset.inter_subset_right, (mem_cliqueEdges_iff.mp heA).2⟩
      have ht'2T2 := (Finset.mem_product.mp (Finset.mem_filter.mp ht').1).2
      have hBeq : t'.2 = s.1.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (td.hT₂.2.2 _ ht'2T2 _ h2T2 hne) heT'2 (td.outEdge_mem_neg hs)
      have hteq : t' = s.1 := Prod.ext (td.twin_partner_unique_right ht' (hBeq ▸ ht)) hBeq
      subst hteq
      exact (td.apexNeg_spec ht).2.2.1 (hsb (Finset.mem_insert_self (td.apexNeg s.1) {s.2}))
    have hsp' := td.apexPos_spec ht'
    obtain ⟨x, hxe, hxnot⟩ := Finset.not_subset.mp hnotBody
    have hx_eq : x = td.apexPos t' := by
      have hx1 : x ∈ t'.1 := hsub hxe
      rw [hsp'.2.2.2, Finset.mem_insert] at hx1
      exact hx1.resolve_right hxnot
    subst hx_eq
    obtain ⟨a, b', hab', heq⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp heA).2
    have ha_or_b : td.apexPos t' = a ∨ td.apexPos t' = b' := by
      have : td.apexPos t' ∈ ({a, b'} : Finset V) := heq ▸ hxe
      simpa using this
    rcases ha_or_b with rfl | rfl
    · have hb'B : b' ∈ body t' := by
        have hb'1 : b' ∈ t'.1 := hsub (heq ▸ by simp)
        rw [hsp'.2.2.2, Finset.mem_insert] at hb'1
        exact hb'1.resolve_left hab'.symm
      exact hnotIn ⟨(t', b'), td.mem_slots_iff.mpr ⟨ht', hb'B⟩, heq.symm⟩
    · have haB : a ∈ body t' := by
        have ha1 : a ∈ t'.1 := hsub (heq ▸ by simp)
        rw [hsp'.2.2.2, Finset.mem_insert] at ha1
        exact ha1.resolve_left hab'
      exact hnotIn ⟨(t', a), td.mem_slots_iff.mpr ⟨ht', haB⟩, (heq.trans (Finset.pair_comm _ _)).symm⟩
  · rintro ⟨hePos, hnotNeg⟩
    rcases Finset.mem_biUnion.mp hePos with ⟨A, hAR1, heA⟩
    have hAT1 := (Finset.mem_sdiff.mp hAR1).1
    have heE : e ∈ E := by rw [← td.hT₁.2.1]; exact Finset.mem_biUnion.mpr ⟨A, hAT1, heA⟩
    have hnotIn : ¬ ∃ s ∈ td.slots, td.inEdge s = e := by
      rintro ⟨s, hs, rfl⟩
      rcases td.mem_slots_iff.mp hs with ⟨ht, _⟩
      have h1T1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
      have hAeq : A = s.1.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (td.hT₁.2.2 A hAT1 _ h1T1 hne) heA (td.inEdge_mem_pos hs)
      exact (Finset.mem_sdiff.mp hAR1).2 (Finset.mem_image.mpr ⟨s.1, ht, hAeq.symm⟩)
    rw [← td.hT₂.2.1] at heE
    rcases Finset.mem_biUnion.mp heE with ⟨B, hBT2, heB⟩
    have hBtwin : B ∈ td.twinPairs.image Prod.snd := by
      by_contra hnot
      exact hnotNeg (Finset.mem_biUnion.mpr ⟨B, Finset.mem_sdiff.mpr ⟨hBT2, hnot⟩, heB⟩)
    rcases Finset.mem_image.mp hBtwin with ⟨t, ht, rfl⟩
    have hnotBody : ¬ (e ⊆ body t) := by
      intro hsb
      have heT1 : e ∈ cliqueEdges t.1 :=
        mem_cliqueEdges_iff.mpr ⟨hsb.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp heB).2⟩
      have h1T1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
      have hAeq : A = t.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (td.hT₁.2.2 A hAT1 _ h1T1 hne) heA heT1
      exact (Finset.mem_sdiff.mp hAR1).2 (Finset.mem_image.mpr ⟨t, ht, hAeq.symm⟩)
    have hsp := td.apexNeg_spec ht
    have hsub := (mem_cliqueEdges_iff.mp heB).1
    obtain ⟨x, hxe, hxnot⟩ := Finset.not_subset.mp hnotBody
    have hx_eq : x = td.apexNeg t := by
      have hx2 : x ∈ t.2 := hsub hxe
      rw [hsp.2.2.2, Finset.mem_insert] at hx2
      exact hx2.resolve_right hxnot
    subst hx_eq
    obtain ⟨a, b', hab', rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp heB).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
    refine ⟨?_, hnotIn⟩
    rcases hxe with rfl | rfl
    · have hb'B : b' ∈ body t := by
        have hb'2 : b' ∈ t.2 := hsub (by simp)
        rw [hsp.2.2.2, Finset.mem_insert] at hb'2
        exact hb'2.resolve_left hab'.symm
      exact ⟨(t, b'), td.mem_slots_iff.mpr ⟨ht, hb'B⟩, rfl⟩
    · have haB : a ∈ body t := by
        have ha2 : a ∈ t.2 := hsub (by simp)
        rw [hsp.2.2.2, Finset.mem_insert] at ha2
        exact ha2.resolve_left hab'
      exact ⟨(t, a), td.mem_slots_iff.mpr ⟨ht, haB⟩, Finset.pair_comm _ _⟩

/-! #### Trail Partition of Twin Slots -/

/-- Direct directed transition step `s₁ → s₂` in `td.slots`: `outEdge s₁ = inEdge s₂`. -/
def slotStep (s₁ s₂ : (Finset V × Finset V) × V) : Prop :=
  s₁ ∈ td.slots ∧ s₂ ∈ td.slots ∧ td.outEdge s₁ = td.inEdge s₂

/-- Undirected trail equivalence on `td.slots`. -/
def sameTrail (s₁ s₂ : (Finset V × Finset V) × V) : Prop :=
  Relation.EqvGen td.slotStep s₁ s₂

lemma sameTrail_mem_slots_iff {s₁ s₂ : (Finset V × Finset V) × V} (h : td.sameTrail s₁ s₂) :
    s₁ ∈ td.slots ↔ s₂ ∈ td.slots := by
  induction h with
  | rel _ _ hs => exact ⟨fun _ => hs.2.1, fun _ => hs.1⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The trail containing `s ∈ td.slots`, and the finite set of all trails `td.trails`. -/
noncomputable def trailOf (s : (Finset V × Finset V) × V) : Finset ((Finset V × Finset V) × V) := by
  classical
  exact td.slots.filter (fun s' => td.sameTrail s s')

noncomputable def trails : Finset (Finset ((Finset V × Finset V) × V)) :=
  td.slots.image td.trailOf

lemma mem_trailOf_iff {s s' : (Finset V × Finset V) × V} :
    s' ∈ td.trailOf s ↔ s' ∈ td.slots ∧ td.sameTrail s s' := by
  classical
  simp [trailOf]

lemma trailOf_eq_iff {s₁ s₂ : (Finset V × Finset V) × V} (_h1 : s₁ ∈ td.slots) (h2 : s₂ ∈ td.slots) :
    td.trailOf s₁ = td.trailOf s₂ ↔ td.sameTrail s₁ s₂ := by
  constructor
  · intro h
    have : s₂ ∈ td.trailOf s₁ := h ▸ (td.mem_trailOf_iff.mpr ⟨h2, Relation.EqvGen.refl _⟩)
    exact (td.mem_trailOf_iff.mp this).2
  · intro h12
    ext s
    simp only [mem_trailOf_iff]
    exact ⟨fun ⟨hs, h⟩ => ⟨hs, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h12) h⟩,
           fun ⟨hs, h⟩ => ⟨hs, Relation.EqvGen.trans _ _ _ h12 h⟩⟩

lemma trails_sub_slots {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.trails) : τ ⊆ td.slots := by
  rcases Finset.mem_image.mp hτ with ⟨s, _, rfl⟩
  intro s' hs'; exact (td.mem_trailOf_iff.mp hs').1

lemma trails_nonempty {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.trails) : τ.Nonempty := by
  rcases Finset.mem_image.mp hτ with ⟨s, hs, rfl⟩
  exact ⟨s, td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩⟩

lemma trails_pairwise_disjoint :
    Set.PairwiseDisjoint (td.trails : Set (Finset ((Finset V × Finset V) × V))) id := by
  intro τ₁ h1 τ₂ h2 hne
  rw [Finset.mem_coe] at h1 h2
  dsimp only [Function.onFun, id_eq]
  rcases Finset.mem_image.mp h1 with ⟨s₁, hs₁, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨s₂, hs₂, rfl⟩
  rw [Finset.disjoint_left]; intro s h1s h2s
  have h12 : td.sameTrail s₁ s₂ :=
    Relation.EqvGen.trans _ _ _ (td.mem_trailOf_iff.mp h1s).2 (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp h2s).2)
  exact hne ((td.trailOf_eq_iff hs₁ hs₂).mpr h12)

lemma trails_biUnion_eq_slots : td.trails.biUnion id = td.slots := by
  ext s
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨τ, hτ, hs⟩; exact td.trails_sub_slots hτ hs
  · intro hs; exact ⟨td.trailOf s, Finset.mem_image_of_mem _ hs, td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩⟩

/-- Inside any trail `τ`, `inEdge` and `outEdge` agree on all internal edges and differ ONLY at
`τ.image inEdge ∩ Estart` and `τ.image outEdge ∩ Eend`! -/
lemma trail_in_sdiff_out {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.trails) :
    τ.image td.inEdge \ τ.image td.outEdge = τ.image td.inEdge ∩ td.Estart := by
  rcases Finset.mem_image.mp hτ with ⟨s₀, hs₀, rfl⟩
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hnot⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rw [← td.inEdge_sdiff_outEdge, Finset.mem_sdiff]
    refine ⟨Finset.mem_image_of_mem _ (td.mem_trailOf_iff.mp hs).1, ?_⟩
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨s', hs', hstep⟩
    have hs'in : s' ∈ td.trailOf s₀ := td.mem_trailOf_iff.mpr ⟨hs',
      Relation.EqvGen.trans _ _ _ (td.mem_trailOf_iff.mp hs).2
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hs', (td.mem_trailOf_iff.mp hs).1, hstep⟩))⟩
    exact hnot ⟨s', hs'in, hstep⟩
  · rintro ⟨⟨s, hs, rfl⟩, heSt⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rw [← td.inEdge_sdiff_outEdge, Finset.mem_sdiff] at heSt
    rintro ⟨s', hs', heq⟩
    exact heSt.2 (Finset.mem_image.mpr ⟨s', (td.mem_trailOf_iff.mp hs').1, heq⟩)

lemma trail_out_sdiff_in {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.trails) :
    τ.image td.outEdge \ τ.image td.inEdge = τ.image td.outEdge ∩ td.Eend := by
  rcases Finset.mem_image.mp hτ with ⟨s₀, hs₀, rfl⟩
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hnot⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rw [← td.outEdge_sdiff_inEdge, Finset.mem_sdiff]
    refine ⟨Finset.mem_image_of_mem _ (td.mem_trailOf_iff.mp hs).1, ?_⟩
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨s', hs', hstep⟩
    have hs'in : s' ∈ td.trailOf s₀ := td.mem_trailOf_iff.mpr ⟨hs',
      Relation.EqvGen.trans _ _ _ (td.mem_trailOf_iff.mp hs).2
        (Relation.EqvGen.rel _ _ ⟨(td.mem_trailOf_iff.mp hs).1, hs', hstep.symm⟩)⟩
    exact hnot ⟨s', hs'in, hstep⟩
  · rintro ⟨⟨s, hs, rfl⟩, heEnd⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rw [← td.outEdge_sdiff_inEdge, Finset.mem_sdiff] at heEnd
    rintro ⟨s', hs', heq⟩
    exact heEnd.2 (Finset.mem_image.mpr ⟨s', (td.mem_trailOf_iff.mp hs').1, heq⟩)

/-- Every trail `τ` has AT MOST ONE start edge in `Estart` and the SAME number (0 or 1!) of end edges
in `Eend`! (Because every `s` has in-degree ≤ 1 and out-degree ≤ 1 in `slotStep`.) -/
lemma trail_start_card_eq_end_card {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.trails) :
    (τ.image td.inEdge ∩ td.Estart).card = (τ.image td.outEdge ∩ td.Eend).card := by
  have h1 := Finset.card_sdiff_add_card_inter (τ.image td.inEdge) (τ.image td.outEdge)
  have h2 := Finset.card_sdiff_add_card_inter (τ.image td.outEdge) (τ.image td.inEdge)
  rw [Finset.inter_comm] at h2
  rw [td.trail_in_sdiff_out hτ] at h1
  rw [td.trail_out_sdiff_in hτ] at h2
  have hc1 : (τ.image td.inEdge).card = τ.card :=
    Finset.card_image_of_injOn (td.inEdge_injOn.mono (td.trails_sub_slots hτ))
  have hc2 : (τ.image td.outEdge).card = τ.card :=
    Finset.card_image_of_injOn (td.outEdge_injOn.mono (td.trails_sub_slots hτ))
  omega

lemma trail_start_card_le_one {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.trails) :
    (τ.image td.inEdge ∩ td.Estart).card ≤ 1 := by
  -- Every slot in `τ` is `ReflTransGen`-reachable forward from any initial slot `s₁`!
  -- Specifically, if `s₁ ∈ τ` has `inEdge s₁ ∈ Estart`, let `F := {s ∈ τ | ReflTransGen slotStep s₁ s}`.
  -- Then `F` is closed under both forward AND backward `slotStep` (since every `s ≠ s₁` in `F` has its
  -- unique predecessor ALREADY in `F`, and `s₁` has NO predecessor!), so `F = τ`, hence `s₁` is unique!
  by_contra hgt
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (τ.image td.inEdge ∩ td.Estart).card)
  rcases Finset.mem_image.mp (Finset.mem_inter.mp he₁).1 with ⟨s₁, hs₁, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp he₂).1 with ⟨s₂, hs₂, rfl⟩
  have hst1 : td.inEdge s₁ ∈ td.Estart := (Finset.mem_inter.mp he₁).2
  have hst2 : td.inEdge s₂ ∈ td.Estart := (Finset.mem_inter.mp he₂).2
  have hnoPred : ∀ s ∈ td.slots, td.inEdge s ∈ td.Estart → ∀ s', ¬ td.slotStep s' s := by
    intro s _ hst s' ⟨hs', _, hstep⟩
    rw [← td.inEdge_sdiff_outEdge, Finset.mem_sdiff] at hst
    exact hst.2 (Finset.mem_image.mpr ⟨s', hs', hstep⟩)
  -- `F := {s ∈ td.slots | ReflTransGen slotStep s₁ s}` is closed under `slotStep` and its converse!
  have hclosed : ∀ a b, td.slotStep a b →
      (Relation.ReflTransGen td.slotStep s₁ a ↔ Relation.ReflTransGen td.slotStep s₁ b) := by
    intro a b hab
    constructor
    · intro ha; exact ha.tail hab
    · intro hb
      rcases Relation.ReflTransGen.cases_tail hb with heq | ⟨c, h1c, hcb⟩
      · exact absurd hab (heq ▸ hnoPred s₁ (td.trails_sub_slots hτ hs₁) hst1 a)
      · have hca : c = a := td.outEdge_injOn hcb.1 hab.1 (hcb.2.2.trans hab.2.2.symm)
        exact hca ▸ h1c
  -- By induction on `sameTrail s₁ s`, every `s ∈ τ` lies in `F`!
  have hs12 : td.sameTrail s₁ s₂ := by
    rcases Finset.mem_image.mp hτ with ⟨s₀, _, rfl⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs₁).2)
      (td.mem_trailOf_iff.mp hs₂).2
  have hreach : Relation.ReflTransGen td.slotStep s₁ s₂ := by
    have hgen : ∀ x y, td.sameTrail x y →
        (Relation.ReflTransGen td.slotStep s₁ x ↔ Relation.ReflTransGen td.slotStep s₁ y) := by
      intro x y hxy
      induction hxy with
      | rel _ _ hstep => exact hclosed _ _ hstep
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hgen s₁ s₂ hs12).mp Relation.ReflTransGen.refl
  rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨c, _, hcs2⟩
  · exact hne (congrArg td.inEdge heq.symm)
  · exact hnoPred s₂ (td.trails_sub_slots hτ hs₂) hst2 c hcs2

/-- Path trails (`pathTrails`) and cycle trails (`cycleTrails`) partition `td.trails`, with
`pathTrails.card = P`, and every cycle trail has `τ.card ≥ 2`. -/
noncomputable def pathTrails : Finset (Finset ((Finset V × Finset V) × V)) :=
  td.trails.filter (fun τ => (τ.image td.inEdge ∩ td.Estart).Nonempty)

noncomputable def cycleTrails : Finset (Finset ((Finset V × Finset V) × V)) :=
  td.trails.filter (fun τ => ¬ (τ.image td.inEdge ∩ td.Estart).Nonempty)

lemma pathTrail_start_card_eq_one {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.pathTrails) :
    (τ.image td.inEdge ∩ td.Estart).card = 1 ∧ (τ.image td.outEdge ∩ td.Eend).card = 1 := by
  rcases Finset.mem_filter.mp hτ with ⟨hτt, hne⟩
  have hle := td.trail_start_card_le_one hτt
  have hpos := hne.card_pos
  have heq := td.trail_start_card_eq_end_card hτt
  omega

lemma cycleTrail_start_end_empty {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.cycleTrails) :
    τ.image td.inEdge = τ.image td.outEdge ∧
    τ.image td.inEdge ∩ td.Estart = ∅ ∧ τ.image td.outEdge ∩ td.Eend = ∅ := by
  rcases Finset.mem_filter.mp hτ with ⟨hτt, hnot⟩
  have h1 : τ.image td.inEdge ∩ td.Estart = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
  have h2 : τ.image td.outEdge ∩ td.Eend = ∅ :=
    Finset.card_eq_zero.mp (by rw [← td.trail_start_card_eq_end_card hτt, h1, Finset.card_empty])
  have hs1 : τ.image td.inEdge \ τ.image td.outEdge = ∅ := by rw [td.trail_in_sdiff_out hτt, h1]
  have hs2 : τ.image td.outEdge \ τ.image td.inEdge = ∅ := by rw [td.trail_out_sdiff_in hτt, h2]
  exact ⟨Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs1)
    (Finset.sdiff_eq_empty_iff_subset.mp hs2), h1, h2⟩

lemma cycleTrail_card_ge_two {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.cycleTrails) :
    2 ≤ τ.card := by
  have hτt := (Finset.mem_filter.mp hτ).1
  obtain ⟨s, hs⟩ := td.trails_nonempty hτt
  have hEq := (td.cycleTrail_start_end_empty hτ).1
  have hmem : td.outEdge s ∈ τ.image td.inEdge := hEq.symm ▸ Finset.mem_image_of_mem _ hs
  rcases Finset.mem_image.mp hmem with ⟨s', hs', heq⟩
  have hne : s ≠ s' := fun h => td.inEdge_ne_outEdge (td.trails_sub_slots hτt hs) (heq.symm.trans (h ▸ rfl)).symm
  exact Finset.one_lt_card.mpr ⟨s, hs, s', hs', hne⟩

/-- Unique start and end edges of a path trail `τ ∈ td.pathTrails`. -/
noncomputable def startEdge (τ : Finset ((Finset V × Finset V) × V)) : Finset V :=
  if h : (τ.image td.inEdge ∩ td.Estart).Nonempty then Classical.choose h else ∅

noncomputable def endEdge (τ : Finset ((Finset V × Finset V) × V)) : Finset V :=
  if h : (τ.image td.outEdge ∩ td.Eend).Nonempty then Classical.choose h else ∅

lemma startEdge_spec {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.pathTrails) :
    τ.image td.inEdge ∩ td.Estart = {td.startEdge τ} ∧ td.startEdge τ ∈ td.Estart := by
  have hne := (Finset.mem_filter.mp hτ).2
  have hmem : td.startEdge τ ∈ τ.image td.inEdge ∩ td.Estart := by
    simp only [startEdge, hne, ↓reduceDIte]; exact Classical.choose_spec hne
  have hc := (td.pathTrail_start_card_eq_one hτ).1
  have heq : τ.image td.inEdge ∩ td.Estart = {td.startEdge τ} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by rw [hc]; simp)).symm
  exact ⟨heq, (Finset.mem_inter.mp hmem).2⟩

lemma endEdge_spec {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.pathTrails) :
    τ.image td.outEdge ∩ td.Eend = {td.endEdge τ} ∧ td.endEdge τ ∈ td.Eend := by
  have hc := (td.pathTrail_start_card_eq_one hτ).2
  have hne : (τ.image td.outEdge ∩ td.Eend).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : td.endEdge τ ∈ τ.image td.outEdge ∩ td.Eend := by
    simp only [endEdge, hne, ↓reduceDIte]; exact Classical.choose_spec hne
  have heq : τ.image td.outEdge ∩ td.Eend = {td.endEdge τ} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by rw [hc]; simp)).symm
  exact ⟨heq, (Finset.mem_inter.mp hmem).2⟩

lemma startEdge_bij : Set.BijOn td.startEdge ↑td.pathTrails ↑td.Estart := by
  refine ⟨fun τ hτ => (td.startEdge_spec hτ).2, ?_, ?_⟩
  · intro τ₁ h1 τ₂ h2 heq
    have hm1 : td.startEdge τ₁ ∈ τ₁.image td.inEdge := (Finset.mem_inter.mp (by rw [(td.startEdge_spec h1).1]; simp)).1
    have hm2 : td.startEdge τ₂ ∈ τ₂.image td.inEdge := (Finset.mem_inter.mp (by rw [(td.startEdge_spec h2).1]; simp)).1
    rcases Finset.mem_image.mp hm1 with ⟨s₁, hs₁, h1e⟩
    rcases Finset.mem_image.mp hm2 with ⟨s₂, hs₂, h2e⟩
    have hseq : s₁ = s₂ := td.inEdge_injOn (td.trails_sub_slots (Finset.mem_filter.mp h1).1 hs₁)
      (td.trails_sub_slots (Finset.mem_filter.mp h2).1 hs₂) (h1e.trans (heq.trans h2e.symm))
    by_contra hne
    exact Finset.disjoint_left.mp (td.trails_pairwise_disjoint (Finset.mem_filter.mp h1).1
      (Finset.mem_filter.mp h2).1 hne) hs₁ (hseq ▸ hs₂)
  · intro e he
    have heIn : e ∈ td.slots.image td.inEdge := (Finset.mem_sdiff.mp (td.inEdge_sdiff_outEdge.symm ▸ he)).1
    rcases Finset.mem_image.mp heIn with ⟨s, hs, rfl⟩
    have hτt : td.trailOf s ∈ td.trails := Finset.mem_image_of_mem _ hs
    have hmem : td.inEdge s ∈ (td.trailOf s).image td.inEdge ∩ td.Estart :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩), he⟩
    have hτp : td.trailOf s ∈ td.pathTrails := Finset.mem_filter.mpr ⟨hτt, ⟨_, hmem⟩⟩
    rw [(td.startEdge_spec hτp).1, Finset.mem_singleton] at hmem
    exact ⟨td.trailOf s, hτp, hmem.symm⟩

lemma endEdge_bij : Set.BijOn td.endEdge ↑td.pathTrails ↑td.Eend := by
  refine ⟨fun τ hτ => (td.endEdge_spec hτ).2, ?_, ?_⟩
  · intro τ₁ h1 τ₂ h2 heq
    have hm1 : td.endEdge τ₁ ∈ τ₁.image td.outEdge := (Finset.mem_inter.mp (by rw [(td.endEdge_spec h1).1]; simp)).1
    have hm2 : td.endEdge τ₂ ∈ τ₂.image td.outEdge := (Finset.mem_inter.mp (by rw [(td.endEdge_spec h2).1]; simp)).1
    rcases Finset.mem_image.mp hm1 with ⟨s₁, hs₁, h1e⟩
    rcases Finset.mem_image.mp hm2 with ⟨s₂, hs₂, h2e⟩
    have hseq : s₁ = s₂ := td.outEdge_injOn (td.trails_sub_slots (Finset.mem_filter.mp h1).1 hs₁)
      (td.trails_sub_slots (Finset.mem_filter.mp h2).1 hs₂) (h1e.trans (heq.trans h2e.symm))
    by_contra hne
    exact Finset.disjoint_left.mp (td.trails_pairwise_disjoint (Finset.mem_filter.mp h1).1
      (Finset.mem_filter.mp h2).1 hne) hs₁ (hseq ▸ hs₂)
  · intro e he
    have heOut : e ∈ td.slots.image td.outEdge := (Finset.mem_sdiff.mp (td.outEdge_sdiff_inEdge.symm ▸ he)).1
    rcases Finset.mem_image.mp heOut with ⟨s, hs, rfl⟩
    have hτt : td.trailOf s ∈ td.trails := Finset.mem_image_of_mem _ hs
    have hmem : td.outEdge s ∈ (td.trailOf s).image td.outEdge ∩ td.Eend :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩), he⟩
    have hne : ((td.trailOf s).image td.inEdge ∩ td.Estart).Nonempty :=
      Finset.card_pos.mp (by rw [td.trail_start_card_eq_end_card hτt]; exact Finset.Nonempty.card_pos ⟨_, hmem⟩)
    have hτp : td.trailOf s ∈ td.pathTrails := Finset.mem_filter.mpr ⟨hτt, hne⟩
    rw [(td.endEdge_spec hτp).1, Finset.mem_singleton] at hmem
    exact ⟨td.trailOf s, hτp, hmem.symm⟩

lemma pathTrails_card : td.pathTrails.card = td.P :=
  Finset.card_bij (fun τ _ => td.startEdge τ) (fun τ h => td.startEdge_bij.1 h)
    (fun _ h1 _ h2 h => td.startEdge_bij.2.1 h1 h2 h)
    (fun e he => by rcases td.startEdge_bij.2.2 he with ⟨τ, hτ, h⟩; exact ⟨τ, hτ, h⟩)

/-! #### Universal Telescoping Identity Along Any Trail -/

/-- **Telescoping identity over any abelian group `G`:**
For every trail `τ ∈ td.trails` and every `f : V → G`:
- if `τ ∈ td.cycleTrails`, `∑ s ∈ τ, (f (apexPos s.1) - f (apexNeg s.1)) = 0`;
- if `τ ∈ td.pathTrails`, `∑ s ∈ τ, (f (apexPos s.1) - f (apexNeg s.1)) = (∑ v ∈ startEdge τ, f v) - (∑ v ∈ endEdge τ, f v)`. -/
lemma trail_telescope {G : Type*} [AddCommGroup G] (f : V → G)
    {τ : Finset ((Finset V × Finset V) × V)} (hτ : τ ∈ td.trails) :
    (∑ s ∈ τ, (f (td.apexPos s.1) - f (td.apexNeg s.1))) =
      if τ ∈ td.pathTrails then
        (∑ v ∈ td.startEdge τ, f v) - (∑ v ∈ td.endEdge τ, f v)
      else 0 := by
  -- Step 1: Rewrite each summand as `(∑ v ∈ inEdge s, f v) - (∑ v ∈ outEdge s, f v)`!
  have hterm : ∀ s ∈ τ, f (td.apexPos s.1) - f (td.apexNeg s.1) =
      (∑ v ∈ td.inEdge s, f v) - (∑ v ∈ td.outEdge s, f v) := by
    intro s hs
    rcases td.mem_slots_iff.mp (td.trails_sub_slots hτ hs) with ⟨ht, hw⟩
    have hne1 : td.apexPos s.1 ≠ s.2 := fun h => (td.apexPos_spec ht).2.2.1 (h ▸ hw)
    have hne2 : td.apexNeg s.1 ≠ s.2 := fun h => (td.apexNeg_spec ht).2.2.1 (h ▸ hw)
    simp only [inEdge, outEdge, Finset.sum_pair hne1, Finset.sum_pair hne2]
    abel
  have hsum : (∑ s ∈ τ, (f (td.apexPos s.1) - f (td.apexNeg s.1))) =
      (∑ e ∈ τ.image td.inEdge, ∑ v ∈ e, f v) - (∑ e ∈ τ.image td.outEdge, ∑ v ∈ e, f v) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_image (td.inEdge_injOn.mono (td.trails_sub_slots hτ)),
      Finset.sum_image (td.outEdge_injOn.mono (td.trails_sub_slots hτ))]
  rw [hsum]
  -- Cancel the common intersection `τ.image inEdge ∩ τ.image outEdge`!
  let F := fun e : Finset V => ∑ v ∈ e, f v
  have h1 : (∑ e ∈ τ.image td.inEdge, F e) =
      (∑ e ∈ τ.image td.inEdge \ τ.image td.outEdge, F e) +
      (∑ e ∈ τ.image td.inEdge ∩ τ.image td.outEdge, F e) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have h2 : (∑ e ∈ τ.image td.outEdge, F e) =
      (∑ e ∈ τ.image td.outEdge \ τ.image td.inEdge, F e) +
      (∑ e ∈ τ.image td.inEdge ∩ τ.image td.outEdge, F e) := by
    rw [Finset.inter_comm (τ.image td.inEdge), ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hdiff : (∑ e ∈ τ.image td.inEdge, F e) - (∑ e ∈ τ.image td.outEdge, F e) =
      (∑ e ∈ τ.image td.inEdge \ τ.image td.outEdge, F e) -
      (∑ e ∈ τ.image td.outEdge \ τ.image td.inEdge, F e) := by
    rw [h1, h2]; abel
  rw [show (∑ e ∈ τ.image td.inEdge, ∑ v ∈ e, f v) - (∑ e ∈ τ.image td.outEdge, ∑ v ∈ e, f v) =
      (∑ e ∈ τ.image td.inEdge, F e) - (∑ e ∈ τ.image td.outEdge, F e) from rfl, hdiff,
    td.trail_in_sdiff_out hτ, td.trail_out_sdiff_in hτ]
  by_cases hp : τ ∈ td.pathTrails
  · simp only [hp, ↓reduceIte, (td.startEdge_spec hp).1, (td.endEdge_spec hp).1, Finset.sum_singleton, F]
  · have hc : τ ∈ td.cycleTrails := Finset.mem_filter.mpr ⟨hτ, fun h => hp (Finset.mem_filter.mpr ⟨hτ, h⟩)⟩
    simp only [hp, ↓reduceIte, (td.cycleTrail_start_end_empty hc).2.1, (td.cycleTrail_start_end_empty hc).2.2,
      Finset.sum_empty, sub_self]

/-! #### Free vs. Fixed Twins, Contracted Symbols, and Weighted Bipartite Rank on Each Component -/

/-- A twin pair is *fixed* if both apices lie in `X`, and *free* otherwise. -/
def isFixed (t : Finset V × Finset V) : Prop := td.apexPos t ∈ td.X ∧ td.apexNeg t ∈ td.X
def isFree (t : Finset V × Finset V) : Prop := ¬ td.isFixed t

noncomputable def freeTwins : Finset (Finset V × Finset V) := by
  classical
  exact td.twinPairs.filter td.isFree

noncomputable def fixedTwins : Finset (Finset V × Finset V) := by
  classical
  exact td.twinPairs.filter td.isFixed

/-- Contract all vertices of `X` into `none` (`*`), leaving `v ∉ X` as `some v`. -/
def sym (v : V) : Option V := if v ∈ td.X then none else some v

lemma sym_apexPos_ne_apexNeg {t : Finset V × Finset V} (ht : t ∈ td.freeTwins) :
    td.sym (td.apexPos t) ≠ td.sym (td.apexNeg t) := by
  classical
  rcases Finset.mem_filter.mp ht with ⟨htp, hfree⟩
  dsimp only [sym]
  by_cases h1 : td.apexPos t ∈ td.X <;> by_cases h2 : td.apexNeg t ∈ td.X
  · exact absurd ⟨h1, h2⟩ hfree
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2, td.apexPos_ne_apexNeg htp]

/-- Slots belonging to free twins (`freeSlots`), and bipartite incidence between `freeTwins` and `trails`. -/
noncomputable def freeSlots : Finset ((Finset V × Finset V) × V) :=
  td.slots.filter (fun s => s.1 ∈ td.freeTwins)

noncomputable def fixedSlots : Finset ((Finset V × Finset V) × V) :=
  td.slots.filter (fun s => s.1 ∉ td.freeTwins)

/-- Undirected adjacency in the `(freeTwins ⊕ trails)` bipartite multigraph. -/
def ftAdj (u v : (Finset V × Finset V) ⊕ Finset ((Finset V × Finset V) × V)) : Prop :=
  ∃ s ∈ td.freeSlots,
    (u = Sum.inl s.1 ∧ v = Sum.inr (td.trailOf s)) ∨
    (u = Sum.inr (td.trailOf s) ∧ v = Sum.inl s.1)

lemma ftAdj_symm {u v} (h : td.ftAdj u v) : td.ftAdj v u := by
  rcases h with ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨s, hs, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨s, hs, Or.inl ⟨h2, h1⟩⟩

lemma ftReach_symm {u v} (h : Relation.ReflTransGen td.ftAdj u v) :
    Relation.ReflTransGen td.ftAdj v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (td.ftAdj_symm hs) ih

/-- Trails that contain at least one free slot (`freeTrails`) vs fixed-only trails (`fixedTrails`). -/
noncomputable def freeTrails : Finset (Finset ((Finset V × Finset V) × V)) :=
  td.trails.filter (fun τ => (τ ∩ td.freeSlots).Nonempty)

noncomputable def fixedTrails : Finset (Finset ((Finset V × Finset V) × V)) :=
  td.trails.filter (fun τ => ¬ (τ ∩ td.freeSlots).Nonempty)

/-- The free component of a free twin `t`: its twin set `compTwins` and trail set `compTrails`. -/
noncomputable def compTwins (t : Finset V × Finset V) : Finset (Finset V × Finset V) := by
  classical
  exact td.freeTwins.filter (fun t' => Relation.ReflTransGen td.ftAdj (Sum.inl t) (Sum.inl t'))

noncomputable def compTrails (t : Finset V × Finset V) : Finset (Finset ((Finset V × Finset V) × V)) := by
  classical
  exact td.freeTrails.filter (fun τ => Relation.ReflTransGen td.ftAdj (Sum.inl t) (Sum.inr τ))

/-- Visible vertices on a trail `τ` (endpoints of all `inEdge s` and `outEdge s` for `s ∈ τ`)
and visible symbols `sym` on a collection of trails `J_tr`. -/
noncomputable def trailVerts (τ : Finset ((Finset V × Finset V) × V)) : Finset V :=
  τ.biUnion (fun s => td.inEdge s ∪ td.outEdge s)

noncomputable def compVisSyms (J_tr : Finset (Finset ((Finset V × Finset V) × V))) : Finset (Option V) :=
  (J_tr.biUnion td.trailVerts).image td.sym

/-- **Key Free-Component Rank Bound (Paper Eq. 10 & Eq. 11):**
For any free twin `t₀ ∈ td.freeTwins`, let `J_tw := td.compTwins t₀` (size `r`),
`J_tr := td.compTrails t₀` (containing `k` paths and `z` cycles), and `Vis := td.compVisSyms J_tr`.
Then:
1. `td.d * r ≥ 2 * (Vis.card - c + k + z - 1)` where `c` is the number of connected components of
   the auxiliary graph `D_J` on `Vis` with edges `{sym (apexPos t), sym (apexNeg t)}` (`t ∈ J_tw`), AND
2. `z ≥ c - 1` (so `td.d * r ≥ 2 * (Vis.card + k - 2)` ALWAYS!),
3. If `none ∈ Vis`, then `Vis.card = (J_tr.biUnion td.trailVerts \ td.X).card + 1`, giving
   `td.d * r + 2 ≥ 2 * (J_tr.biUnion td.trailVerts \ td.X).card + 2 * k`! -/
theorem free_comp_rank_bound {t₀ : Finset V × Finset V} (ht₀ : t₀ ∈ td.freeTwins) :
    let J_tw := td.compTwins t₀
    let J_tr := td.compTrails t₀
    let Vis := td.compVisSyms J_tr
    let k := (J_tr ∩ td.pathTrails).card
    2 * (Vis.card + k) ≤ td.d * J_tw.card + 4 := by
  classical
  intro J_tw J_tr Vis k
  -- Pick a prime divisor `p` of `d = q - 1 ≥ 3` and work over `K := RatFunc (ZMod p)`!
  obtain ⟨p, hp_prime, hpd⟩ := Nat.exists_prime_and_dvd (by have := td.hd_ge3; omega : td.d ≠ 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  let K := RatFunc (ZMod p)
  -- Define the free slots belonging to this component: `E_J := {s ∈ freeSlots | s.1 ∈ J_tw}`!
  let E_J := td.freeSlots.filter (fun s => s.1 ∈ J_tw)
  have hEJ_card : E_J.card = td.d * J_tw.card := by
    have hbi : E_J = J_tw.biUnion (fun t => (body t).image (fun w => (t, w))) := by
      ext ⟨t, w⟩
      simp only [E_J, freeSlots, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, mem_slots_iff]
      constructor
      · rintro ⟨⟨⟨_, hw⟩, _⟩, htJ⟩; exact ⟨t, htJ, w, hw, rfl⟩
      · rintro ⟨t', ht'J, w', hw', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have htFree := (Finset.mem_filter.mp ht'J).1
        exact ⟨⟨⟨(Finset.mem_filter.mp htFree).1, hw'⟩, htFree⟩, ht'J⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ t ∈ J_tw, ((body t).image (fun w => (t, w))).card
          = ∑ _t ∈ J_tw, td.d := Finset.sum_congr rfl fun t ht => by
              have htp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
              rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), td.body_card htp, d]
        _ = td.d * J_tw.card := by simp [mul_comm]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro s h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  -- Every `s ∈ E_J` has `trailOf s ∈ J_tr`, and every `s ∈ τ ∩ freeSlots` (`τ ∈ J_tr`) has `s ∈ E_J`!
  have hs_trail_mem : ∀ s ∈ E_J, td.trailOf s ∈ J_tr := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsf, htJ⟩
    have hss := (Finset.mem_filter.mp hsf).1
    have hτt : td.trailOf s ∈ td.trails := Finset.mem_image_of_mem _ hss
    have hτfree : td.trailOf s ∈ td.freeTrails := Finset.mem_filter.mpr ⟨hτt,
      ⟨s, Finset.mem_inter.mpr ⟨td.mem_trailOf_iff.mpr ⟨hss, Relation.EqvGen.refl _⟩, hsf⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨hτfree,
      (Finset.mem_filter.mp htJ).2.tail ⟨s, hsf, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hτ_slot_mem : ∀ τ ∈ J_tr, ∀ s ∈ τ, s ∈ td.freeSlots → s ∈ E_J := by
    intro τ hτ s hs hsf
    have hτreach := (Finset.mem_filter.mp hτ).2
    have hτeq : td.trailOf s = τ := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 with ⟨s', hs', rfl⟩
      exact (td.trailOf_eq_iff (Finset.mem_filter.mp hsf).1 hs').mpr
        (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs).2)
    have htJ : s.1 ∈ J_tw := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsf).2,
      hτreach.tail ⟨s, hsf, Or.inr ⟨congrArg Sum.inr hτeq.symm, rfl⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨hsf, htJ⟩
  -- Define `src : E_J → J_tw` and `dst : E_J → J_tr` for `weighted_bipartite_rank_bound`!
  let src : E_J → J_tw := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
  let dst : E_J → J_tr := fun e => ⟨td.trailOf e.1, hs_trail_mem e.1 e.2⟩
  -- Step 1: Prove `IsBipConnected src dst`!
  have hBipConn : IsBipConnected src dst := by
    -- Every vertex of `J_tw ⊕ J_tr` is reachable from `Sum.inl ⟨t₀, ...⟩`!
    have ht₀J : t₀ ∈ J_tw := Finset.mem_filter.mpr ⟨ht₀, Relation.ReflTransGen.refl⟩
    let Pmem : (Finset V × Finset V) ⊕ Finset ((Finset V × Finset V) × V) → Prop := fun x =>
      match x with | Sum.inl t => t ∈ J_tw | Sum.inr τ => τ ∈ J_tr
    let mkNode : (x : (Finset V × Finset V) ⊕ Finset ((Finset V × Finset V) × V)) → Pmem x → J_tw ⊕ J_tr :=
      fun x hx => match x with | Sum.inl t => Sum.inl ⟨t, hx⟩ | Sum.inr τ => Sum.inr ⟨τ, hx⟩
    have hstep_lift : ∀ a b, td.ftAdj a b → ∀ (ha : Pmem a),
        ∃ (hb : Pmem b), bipAdj src dst (mkNode a ha) (mkNode b hb) := by
      intro a b hab ha
      rcases hab with ⟨s, hsf, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hsE : s ∈ E_J := Finset.mem_filter.mpr ⟨hsf, ha⟩
        refine ⟨hs_trail_mem s hsE, ⟨⟨s, hsE⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
      · have hsτ : s ∈ td.trailOf s := td.mem_trailOf_iff.mpr ⟨(Finset.mem_filter.mp hsf).1, Relation.EqvGen.refl _⟩
        have hsE : s ∈ E_J := hτ_slot_mem _ ha s hsτ hsf
        refine ⟨(Finset.mem_filter.mp hsE).2, ⟨⟨s, hsE⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hfrom_t0 : ∀ x, Relation.ReflTransGen td.ftAdj (Sum.inl t₀) x → ∀ (hx : Pmem x),
        Relation.ReflTransGen (bipAdj src dst) (Sum.inl ⟨t₀, ht₀J⟩) (mkNode x hx) := by
      intro x hreach
      induction hreach with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail y z hy hstep ih =>
        intro hz
        have hy_mem : Pmem y := by
          cases y with
          | inl t =>
            rcases hstep with ⟨s, hsf, ⟨hteq, _⟩ | ⟨habs, _⟩⟩
            · injection hteq with hteq; subst hteq
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsf).2, hy⟩
            · cases habs
          | inr τ =>
            rcases hstep with ⟨s, hsf, ⟨habs, _⟩ | ⟨hτeq, _⟩⟩
            · cases habs
            · injection hτeq with hτeq; subst hτeq
              have hss := (Finset.mem_filter.mp hsf).1
              have hτfree : td.trailOf s ∈ td.freeTrails := Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ hss, ⟨s, Finset.mem_inter.mpr ⟨td.mem_trailOf_iff.mpr ⟨hss, Relation.EqvGen.refl _⟩, hsf⟩⟩⟩
              exact Finset.mem_filter.mpr ⟨hτfree, hy⟩
        obtain ⟨hz', hbip⟩ := hstep_lift y z hstep hy_mem
        exact (ih hy_mem).tail hbip
    have hsymm_bip : ∀ {u v : J_tw ⊕ J_tr}, Relation.ReflTransGen (bipAdj src dst) u v →
        Relation.ReflTransGen (bipAdj src dst) v u := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        refine Relation.ReflTransGen.head ?_ ih
        rcases hs with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨e, Or.inr ⟨h2, h1⟩⟩
        · exact ⟨e, Or.inl ⟨h2, h1⟩⟩
    have hall : ∀ u : J_tw ⊕ J_tr, Relation.ReflTransGen (bipAdj src dst) (Sum.inl ⟨t₀, ht₀J⟩) u := by
      rintro (⟨t, ht⟩ | ⟨τ, hτ⟩)
      · exact hfrom_t0 (Sum.inl t) (Finset.mem_filter.mp ht).2 ht
      · exact hfrom_t0 (Sum.inr τ) (Finset.mem_filter.mp hτ).2 hτ
    intro u v
    exact (hsymm_bip (hall u)).trans (hall v)
  -- Step 2: Assign distinct heights `h : Option V → K` via `RatFunc.X ^ idx` and scalars `w_i = h(a_i*) - h(b_i*)`!
  let eVis : Vis ≃ Fin Vis.card := Vis.equivFin
  let hVal : Option V → K := fun o => if ho : o ∈ Vis then (RatFunc.X : K) ^ (eVis ⟨o, ho⟩).1 else 0
  have hApVis : ∀ t ∈ J_tw, td.sym (td.apexPos t) ∈ Vis ∧ td.sym (td.apexNeg t) ∈ Vis := by
    intro t ht
    have htp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [td.body_card htp]; have := td.hq; omega : 0 < (body t).card)
    have hsE : (t, w) ∈ E_J := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨td.mem_slots_iff.mpr ⟨htp, hw⟩, (Finset.mem_filter.mp ht).1⟩, ht⟩
    have hτJ := hs_trail_mem (t, w) hsE
    have hsτ : (t, w) ∈ td.trailOf (t, w) := td.mem_trailOf_iff.mpr ⟨td.mem_slots_iff.mpr ⟨htp, hw⟩, Relation.EqvGen.refl _⟩
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨_, hτJ,
        Finset.mem_biUnion.mpr ⟨(t, w), hsτ, Finset.mem_union_left _ (by simp [inEdge])⟩⟩),
      Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨_, hτJ,
        Finset.mem_biUnion.mpr ⟨(t, w), hsτ, Finset.mem_union_right _ (by simp [outEdge])⟩⟩)⟩
  let wScal : J_tw → K := fun t => hVal (td.sym (td.apexPos t.1)) - hVal (td.sym (td.apexNeg t.1))
  have hw_nz : ∀ t : J_tw, wScal t ≠ 0 := by
    intro ⟨t, ht⟩ h0
    have heq := sub_eq_zero.mp h0
    have hvis := hApVis t ht
    simp only [hVal, hvis.1, hvis.2, ↓reduceDIte] at heq
    have hidx := ratFunc_X_pow_injective heq
    have hsym := congrArg Subtype.val (eVis.injective (Fin.ext hidx))
    exact td.sym_apexPos_ne_apexNeg (Finset.mem_filter.mp ht).1 hsym
  -- Compute row and column sums of `diag(wScal) * M`!
  let M : Matrix J_tw J_tr K := bipMultMatrix (K := K) src dst
  have hRow : ∀ i : J_tw, ∑ j : J_tr, wScal i * M i j = 0 := by
    intro ⟨t, ht⟩
    rw [← Finset.mul_sum]
    have hsum : (∑ j : J_tr, M ⟨t, ht⟩ j) = ((td.d : ℕ) : K) := by
      simp only [M, bipMultMatrix]
      rw [Finset.sum_comm]
      calc (∑ e : E_J, ∑ j : J_tr, if src e = ⟨t, ht⟩ ∧ dst e = j then (1 : K) else 0)
          = ∑ e : E_J, if src e = ⟨t, ht⟩ then (1 : K) else 0 := Finset.sum_congr rfl fun e _ => by
              rw [Finset.sum_eq_single (dst e)]
              · simp
              · intro j _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = (((Finset.univ : Finset E_J).filter (fun e => src e = ⟨t, ht⟩)).card : K) := by
              rw [Finset.sum_boole]
        _ = ((td.d : ℕ) : K) := by
              congr 1
              have htp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
              have hcard : ((Finset.univ : Finset E_J).filter (fun e => src e = ⟨t, ht⟩)).card = (body t).card := by
                refine Finset.card_bij (fun e _ => e.1.2) ?_ ?_ ?_
                · intro ⟨⟨t', w⟩, he⟩ hfil
                  have heq : t' = t := congrArg Subtype.val (Finset.mem_filter.mp hfil).2
                  exact heq ▸ (td.mem_slots_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
                · intro ⟨⟨t₁, w₁⟩, _⟩ h1 ⟨⟨t₂, w₂⟩, _⟩ h2 hw
                  have h1t : t₁ = t := congrArg Subtype.val (Finset.mem_filter.mp h1).2
                  have h2t : t₂ = t := congrArg Subtype.val (Finset.mem_filter.mp h2).2
                  exact Subtype.ext (Prod.ext (h1t.trans h2t.symm) hw)
                · intro w hw
                  have hsE : (t, w) ∈ E_J := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨td.mem_slots_iff.mpr ⟨htp, hw⟩, (Finset.mem_filter.mp ht).1⟩, ht⟩
                  exact ⟨⟨(t, w), hsE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
              rw [hcard, td.body_card htp, d]
    rw [hsum, ratFunc_zmod_natCast_eq_zero hpd, mul_zero]
  -- Telescoping helper: for any `f : Option V → K` and `τ ∈ J_tr`,
  -- `∑ i : J_tw, (f (sym (apexPos i)) - f (sym (apexNeg i))) * M i ⟨τ, hτ⟩ = 0`!
  have htele_K : ∀ (f : Option V → K) (j : J_tr),
      ∑ i : J_tw, (f (td.sym (td.apexPos i.1)) - f (td.sym (td.apexNeg i.1))) * M i j = 0 := by
    intro f ⟨τ, hτ⟩
    have hsum1 : (∑ i : J_tw, (f (td.sym (td.apexPos i.1)) - f (td.sym (td.apexNeg i.1))) * M i ⟨τ, hτ⟩) =
        ∑ s ∈ τ ∩ td.freeSlots, (f (td.sym (td.apexPos s.1)) - f (td.sym (td.apexNeg s.1))) := by
      simp only [M, bipMultMatrix, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc (∑ e : E_J, ∑ i : J_tw, (f (td.sym (td.apexPos i.1)) - f (td.sym (td.apexNeg i.1))) *
              if src e = i ∧ dst e = ⟨τ, hτ⟩ then (1 : K) else 0)
          = ∑ e : E_J, if dst e = ⟨τ, hτ⟩ then
              (f (td.sym (td.apexPos e.1.1)) - f (td.sym (td.apexNeg e.1.1))) else 0 :=
            Finset.sum_congr rfl fun e _ => by
              rw [Finset.sum_eq_single (src e)]
              · by_cases hd : dst e = ⟨τ, hτ⟩ <;> simp [src, hd]
              · intro i _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ e ∈ (Finset.univ : Finset E_J).filter (fun e => dst e = ⟨τ, hτ⟩),
              (f (td.sym (td.apexPos e.1.1)) - f (td.sym (td.apexNeg e.1.1))) := by
            rw [Finset.sum_filter]
        _ = ∑ s ∈ τ ∩ td.freeSlots, (f (td.sym (td.apexPos s.1)) - f (td.sym (td.apexNeg s.1))) := by
            refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
            · intro ⟨s, hsE⟩ hfil
              have hteq : td.trailOf s = τ := congrArg Subtype.val (Finset.mem_filter.mp hfil).2
              have hsf := (Finset.mem_filter.mp hsE).1
              exact Finset.mem_inter.mpr ⟨hteq ▸ td.mem_trailOf_iff.mpr ⟨(Finset.mem_filter.mp hsf).1, Relation.EqvGen.refl _⟩, hsf⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro s hs
              rcases Finset.mem_inter.mp hs with ⟨hsτ, hsf⟩
              have hsE := hτ_slot_mem τ hτ s hsτ hsf
              have hteq : td.trailOf s = τ := by
                rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 with ⟨s', hs', rfl⟩
                exact (td.trailOf_eq_iff (Finset.mem_filter.mp hsf).1 hs').mpr
                  (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hsτ).2)
              exact ⟨⟨s, hsE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hteq⟩, rfl⟩
            · intro _ _; rfl
    rw [hsum1]
    -- Fixed slots in `τ` have `sym (apexPos s.1) = none = sym (apexNeg s.1)` so their difference is `0`!
    have hadd0 : (∑ s ∈ τ ∩ td.freeSlots, (f (td.sym (td.apexPos s.1)) - f (td.sym (td.apexNeg s.1)))) =
        ∑ s ∈ τ, (f (td.sym (td.apexPos s.1)) - f (td.sym (td.apexNeg s.1))) := by
      refine Finset.sum_subset Finset.inter_subset_left fun s hsτ hnot => ?_
      have hnotFree : s.1 ∉ td.freeTwins := fun hf =>
        hnot (Finset.mem_inter.mpr ⟨hsτ, Finset.mem_filter.mpr ⟨td.trails_sub_slots (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hsτ, hf⟩⟩)
      have htp := (td.mem_slots_iff.mp (td.trails_sub_slots (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hsτ)).1
      have hfix : td.isFixed s.1 := by
        by_contra hnf; exact hnotFree (Finset.mem_filter.mpr ⟨htp, hnf⟩)
      simp [sym, hfix.1, hfix.2]
    rw [hadd0, td.trail_telescope (fun v => f (td.sym v)) (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1]
    split_ifs with hp
    · -- Both `startEdge τ` and `endEdge τ` are 2-element subsets of `X`, so both sums equal `2 * f none`!
      have hstSub : td.startEdge τ ⊆ td.X := by
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hp).2).1 with ⟨B, hBR2, heB⟩
        exact (mem_cliqueEdges_iff.mp heB).1.trans fun v hv => Finset.mem_biUnion.mpr ⟨B, Finset.mem_union_right _ hBR2, hv⟩
      have hendSub : td.endEdge τ ⊆ td.X := by
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.endEdge_spec hp).2).1 with ⟨A, hAR1, heA⟩
        exact (mem_cliqueEdges_iff.mp heA).1.trans fun v hv => Finset.mem_biUnion.mpr ⟨A, Finset.mem_union_left _ hAR1, hv⟩
      have hstCard : (td.startEdge τ).card = 2 := by
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hp).2).1 with ⟨_, _, heB⟩
        exact (mem_cliqueEdges_iff.mp heB).2
      have hendCard : (td.endEdge τ).card = 2 := by
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.endEdge_spec hp).2).1 with ⟨_, _, heA⟩
        exact (mem_cliqueEdges_iff.mp heA).2
      have hs1 : (∑ v ∈ td.startEdge τ, f (td.sym v)) = (2 : ℕ) • f none := by
        calc (∑ v ∈ td.startEdge τ, f (td.sym v)) = ∑ _v ∈ td.startEdge τ, f none :=
              Finset.sum_congr rfl fun v hv => by simp [sym, hstSub hv]
          _ = (2 : ℕ) • f none := by rw [Finset.sum_const, hstCard]
      have hs2 : (∑ v ∈ td.endEdge τ, f (td.sym v)) = (2 : ℕ) • f none := by
        calc (∑ v ∈ td.endEdge τ, f (td.sym v)) = ∑ _v ∈ td.endEdge τ, f none :=
              Finset.sum_congr rfl fun v hv => by simp [sym, hendSub hv]
          _ = (2 : ℕ) • f none := by rw [Finset.sum_const, hendCard]
      rw [hs1, hs2, sub_self]
    · rfl
  have hCol : ∀ j : J_tr, ∑ i : J_tw, wScal i * M i j = 0 := htele_K hVal
  -- Step 3: Apply `weighted_bipartite_rank_bound`!
  have hWBR := weighted_bipartite_rank_bound (K := K) src dst hBipConn wScal hw_nz hRow hCol
  -- Step 4: Bound `M.rank ≤ J_tw.card - A.rank` using `A * M = 0`!
  let srcD : J_tw → Vis := fun t => ⟨td.sym (td.apexPos t.1), (hApVis t.1 t.2).1⟩
  let dstD : J_tw → Vis := fun t => ⟨td.sym (td.apexNeg t.1), (hApVis t.1 t.2).2⟩
  let A : Matrix Vis J_tw K := dirIncMatrix (K := K) srcD dstD
  have hAM : A * M = 0 := by
    ext ⟨o, ho⟩ j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have h := htele_K (fun o' => if o' = o then (1 : K) else 0) j
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A, dirIncMatrix, srcD, dstD, Subtype.mk.injEq]
  have hMrank : M.rank + A.rank ≤ J_tw.card := by
    have hsub : LinearMap.range M.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
      rintro y ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAM, Matrix.zero_mulVec]
    have hle := Submodule.finrank_mono hsub
    rw [Matrix.finrank_range_mulVecLin] at hle
    have hRN := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_coe] at hRN
    omega
  have hArank := rank_dirIncMatrix_add_comps (K := K) srcD dstD
  rw [Fintype.card_coe] at hArank
  -- Step 5: Prove `(dirComps srcD dstD).card ≤ z + 1` where `z = (J_tr ∩ cycleTrails).card`!
  let C_D := dirComps srcD dstD
  let Z_tr := J_tr ∩ td.cycleTrails
  -- Along any trail `τ ∈ J_tr`, the set of `D_J`-components of endpoints of `inEdge s` is invariant across `s ∈ τ`!
  have hslot_comp_eq : ∀ τ ∈ J_tr, ∀ s ∈ τ,
      let v1 := td.sym (td.apexPos s.1)
      let v2 := td.sym (td.apexNeg s.1)
      (h1 : v1 ∈ Vis) → (h2 : v2 ∈ Vis) →
      dirComp srcD dstD ⟨v1, h1⟩ = dirComp srcD dstD ⟨v2, h2⟩ := by
    intro τ hτ s hs _ _ h1 h2
    change dirComp srcD dstD ⟨td.sym (td.apexPos s.1), h1⟩ = dirComp srcD dstD ⟨td.sym (td.apexNeg s.1), h2⟩
    by_cases hsf : s ∈ td.freeSlots
    · have hsE := hτ_slot_mem τ hτ s hs hsf
      exact (dirComp_eq_iff srcD dstD _ _).mpr
        (Relation.ReflTransGen.single ⟨⟨s.1, (Finset.mem_filter.mp hsE).2⟩, Or.inl ⟨rfl, rfl⟩⟩)
    · have hss := td.trails_sub_slots (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hs
      have hfix : td.isFixed s.1 := by
        by_contra hnf
        exact hsf (Finset.mem_filter.mpr ⟨hss, Finset.mem_filter.mpr ⟨(td.mem_slots_iff.mp hss).1, hnf⟩⟩)
      have heq : td.sym (td.apexPos s.1) = td.sym (td.apexNeg s.1) := by simp [sym, hfix.1, hfix.2]
      exact congrArg (dirComp srcD dstD) (Subtype.ext heq)
  -- Helper: for any edge `e ⊆ trailVerts τ` (`τ ∈ J_tr`), the set of `D_J`-components of its vertices:
  let edgeComps (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr) (e : Finset V)
      (he : e ⊆ td.trailVerts τ) : Finset (Finset Vis) :=
    e.attach.image fun x =>
      dirComp srcD dstD ⟨td.sym x.1, Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨τ, hτ, he x.2⟩)⟩
  -- For any `s ∈ τ` (`τ ∈ J_tr`), `edgeComps (inEdge s) = edgeComps (outEdge s)`!
  have hstep_comps : ∀ (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr)
      (s : (Finset V × Finset V) × V) (hs : s ∈ τ),
      edgeComps τ hτ (td.inEdge s) (fun v hv => Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ hv⟩) =
      edgeComps τ hτ (td.outEdge s) (fun v hv => Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_right _ hv⟩) := by
    intro τ hτ s hs
    have h1 : td.sym (td.apexPos s.1) ∈ Vis := Finset.mem_image_of_mem _
      (Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ (by simp [inEdge])⟩⟩)
    have h2 : td.sym (td.apexNeg s.1) ∈ Vis := Finset.mem_image_of_mem _
      (Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_right _ (by simp [outEdge])⟩⟩)
    have hcompEq := hslot_comp_eq τ hτ s hs h1 h2
    ext K
    simp only [edgeComps, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [inEdge, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨td.apexNeg s.1, by simp [outEdge], hcompEq.symm⟩
      · exact ⟨s.2, by simp [outEdge], rfl⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [outEdge, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨td.apexPos s.1, by simp [inEdge], hcompEq⟩
      · exact ⟨s.2, by simp [inEdge], rfl⟩
  -- Therefore `edgeComps (inEdge s)` is CONSTANT over all `s ∈ τ`!
  have htrail_const_comps : ∀ (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr)
      (s₁ : (Finset V × Finset V) × V) (hs₁ : s₁ ∈ τ) (s₂ : (Finset V × Finset V) × V) (hs₂ : s₂ ∈ τ),
      edgeComps τ hτ (td.inEdge s₁) (fun v hv => Finset.mem_biUnion.mpr ⟨s₁, hs₁, Finset.mem_union_left _ hv⟩) =
      edgeComps τ hτ (td.inEdge s₂) (fun v hv => Finset.mem_biUnion.mpr ⟨s₂, hs₂, Finset.mem_union_left _ hv⟩) := by
    intro τ hτ s₁ hs₁ s₂ hs₂
    have hτt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1
    have hsame : td.sameTrail s₁ s₂ := by
      rcases Finset.mem_image.mp hτt with ⟨s₀, _, rfl⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs₁).2)
        (td.mem_trailOf_iff.mp hs₂).2
    have hgen : ∀ a b, td.sameTrail a b → ∀ (ha : a ∈ τ) (hb : b ∈ τ),
        edgeComps τ hτ (td.inEdge a) (fun v hv => Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_union_left _ hv⟩) =
        edgeComps τ hτ (td.inEdge b) (fun v hv => Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_left _ hv⟩) := by
      intro a b hab
      induction hab with
      | rel x y hstep =>
        intro hx hy
        rw [hstep_comps τ hτ x hx]
        ext K; simp only [edgeComps, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, hstep.2.2]
      | refl _ => intro _ _; rfl
      | symm _ _ _ ih => intro ha hb; exact (ih hb ha).symm
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz
        have hy : y ∈ τ := by
          rcases Finset.mem_image.mp hτt with ⟨s₀, _, rfl⟩
          exact td.mem_trailOf_iff.mpr
            ⟨(td.sameTrail_mem_slots_iff hxy).mp (td.mem_trailOf_iff.mp hx).1,
             Relation.EqvGen.trans _ _ _ (td.mem_trailOf_iff.mp hx).2 hxy⟩
        exact (ih1 hx hy).trans (ih2 hy hz)
    exact hgen s₁ s₂ hsame hs₁ hs₂
  -- Every trail `τ ∈ J_tr` has a canonical set `trailComps τ ⊆ C_D` of size `1` (if `τ ∈ pathTrails`)
  -- or `≤ 2` (if `τ ∈ cycleTrails`), containing `dirComp(sym v)` for EVERY `v ∈ trailVerts τ`!
  let trailComps (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr) : Finset (Finset Vis) :=
    let hτt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1
    let s := (td.trails_nonempty hτt).choose
    let hs := (td.trails_nonempty hτt).choose_spec
    edgeComps τ hτ (td.inEdge s) (fun v hv => Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ hv⟩)
  have htrailComps_eq : ∀ (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr)
      (s : (Finset V × Finset V) × V) (hs : s ∈ τ),
      edgeComps τ hτ (td.inEdge s) (fun v hv => Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ hv⟩) =
      trailComps τ hτ := fun τ hτ s hs =>
    htrail_const_comps τ hτ s hs _ ((td.trails_nonempty (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1).choose_spec)
  have htrailComps_covers : ∀ (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr)
      (v : V) (hv : v ∈ td.trailVerts τ),
      dirComp srcD dstD ⟨td.sym v, Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨τ, hτ, hv⟩)⟩ ∈ trailComps τ hτ := by
    intro τ hτ v hv
    rcases Finset.mem_biUnion.mp hv with ⟨s, hs, hvs⟩
    rw [← htrailComps_eq τ hτ s hs]
    rcases Finset.mem_union.mp hvs with h1 | h2
    · exact Finset.mem_image.mpr ⟨⟨v, h1⟩, Finset.mem_attach _ _, rfl⟩
    · rw [hstep_comps τ hτ s hs]
      exact Finset.mem_image.mpr ⟨⟨v, h2⟩, Finset.mem_attach _ _, rfl⟩
  have htrailComps_card_le2 : ∀ (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr),
      (trailComps τ hτ).card ≤ 2 := by
    intro τ hτ
    dsimp only [trailComps, edgeComps]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach]
    exact Finset.card_le_two
  have htrailComps_path_card1 : ∀ (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr),
      τ ∈ td.pathTrails → (trailComps τ hτ).card = 1 := by
    intro τ hτ hp
    have hstMem : td.startEdge τ ∈ τ.image td.inEdge :=
      (Finset.mem_inter.mp (by rw [(td.startEdge_spec hp).1]; simp)).1
    rcases Finset.mem_image.mp hstMem with ⟨s, hs, hse⟩
    rw [← htrailComps_eq τ hτ s hs]
    have hstSub : td.inEdge s ⊆ td.X := by
      rw [hse]
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hp).2).1 with ⟨B, hBR2, heB⟩
      exact (mem_cliqueEdges_iff.mp heB).1.trans fun v hv => Finset.mem_biUnion.mpr ⟨B, Finset.mem_union_right _ hBR2, hv⟩
    have hnoneVis : none ∈ Vis := by
      have ha : td.apexPos s.1 ∈ td.inEdge s := by simp [inEdge]
      have hsym : td.sym (td.apexPos s.1) = none := by simp [sym, hstSub ha]
      rw [← hsym]
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ ha⟩⟩)
    have hEq : edgeComps τ hτ (td.inEdge s) (fun v hv => Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ hv⟩) =
        {dirComp srcD dstD ⟨none, hnoneVis⟩} := by
      ext K
      simp only [edgeComps, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hsym : td.sym x = none := by simp [sym, hstSub hx]
        congr 1; exact Subtype.ext hsym
      · rintro rfl
        have ha : td.apexPos s.1 ∈ td.inEdge s := by simp [inEdge]
        refine ⟨td.apexPos s.1, ha, ?_⟩
        have hsym : td.sym (td.apexPos s.1) = none := by simp [sym, hstSub ha]
        congr 1; exact Subtype.ext hsym
    rw [hEq, Finset.card_singleton]
  -- Pick two endpoints `ep1 τ, ep2 τ` for every cycle `τ ∈ Z_tr` covering `trailComps τ`!
  let ep1 (τ : Finset ((Finset V × Finset V) × V)) : Finset Vis :=
    if hτ : τ ∈ J_tr then
      let hτt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1
      let s := (td.trails_nonempty hτt).choose
      let hs := (td.trails_nonempty hτt).choose_spec
      dirComp srcD dstD ⟨td.sym (td.apexPos s.1), Finset.mem_image_of_mem _
        (Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ (by simp [inEdge])⟩⟩)⟩
    else ∅
  let ep2 (τ : Finset ((Finset V × Finset V) × V)) : Finset Vis :=
    if hτ : τ ∈ J_tr then
      let hτt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1
      let s := (td.trails_nonempty hτt).choose
      let hs := (td.trails_nonempty hτt).choose_spec
      dirComp srcD dstD ⟨td.sym s.2, Finset.mem_image_of_mem _
        (Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ (by simp [inEdge])⟩⟩)⟩
    else ∅
  have htrailComps_eq_pair : ∀ (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr),
      trailComps τ hτ = {ep1 τ, ep2 τ} := by
    intro τ hτ
    ext K
    simp only [trailComps, edgeComps, ep1, ep2, hτ, ↓reduceDIte, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [inEdge, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_, by simp [inEdge], rfl⟩
      · exact ⟨_, by simp [inEdge], rfl⟩
  -- Prove `C_D` is connected using edges `{(ep1 τ, ep2 τ) | τ ∈ Z_tr}`!
  let adjC (X₁ X₂ : Finset Vis) : Prop :=
    ∃ τ ∈ Z_tr, (ep1 τ = X₁ ∧ ep2 τ = X₂) ∨ (ep1 τ = X₂ ∧ ep2 τ = X₁)
  have hConnCD : ∀ K₁ ∈ C_D, ∀ K₂ ∈ C_D, Relation.ReflTransGen adjC K₁ K₂ := by
    -- Every `K ∈ C_D` contains some `⟨o, ho⟩` visible on some `τ ∈ J_tr`, so `K ∈ trailComps τ`.
    -- Any two components in `trailComps τ` are `adjC`-reachable (equal if path, linked by `τ` if cycle!).
    -- And along any step `bipAdj src dst` between `t ∈ J_tw` and `τ ∈ J_tr`, `dirComp(sym(apexPos t)) ∈ trailComps τ`!
    have hSameTrailReach : ∀ (τ : Finset ((Finset V × Finset V) × V)) (hτ : τ ∈ J_tr)
        (K₁ K₂ : Finset Vis), K₁ ∈ trailComps τ hτ → K₂ ∈ trailComps τ hτ →
        Relation.ReflTransGen adjC K₁ K₂ := by
      intro τ hτ K₁ K₂ h1 h2
      by_cases hp : τ ∈ td.pathTrails
      · have hc1 := htrailComps_path_card1 τ hτ hp
        obtain ⟨K₀, hK₀⟩ := Finset.card_eq_one.mp hc1
        rw [hK₀, Finset.mem_singleton] at h1 h2
        subst h1; subst h2; exact Relation.ReflTransGen.refl
      · have hτZ : τ ∈ Z_tr := Finset.mem_inter.mpr ⟨hτ, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1,
           fun hne => hp (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1, hne⟩)⟩⟩
        rw [htrailComps_eq_pair τ hτ, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨τ, hτZ, Or.inl ⟨rfl, rfl⟩⟩
        · exact Relation.ReflTransGen.single ⟨τ, hτZ, Or.inr ⟨rfl, rfl⟩⟩
        · exact Relation.ReflTransGen.refl
    -- Map every vertex of `J_tw ⊕ J_tr` to a canonical `D_J`-component:
    let compNode : J_tw ⊕ J_tr → Finset Vis := fun u => match u with
      | Sum.inl t => dirComp srcD dstD (srcD t)
      | Sum.inr τ => ep1 τ.1
    have hbip_to_adjC : ∀ u v : J_tw ⊕ J_tr, Relation.ReflTransGen (bipAdj src dst) u v →
        Relation.ReflTransGen adjC (compNode u) (compNode v) := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hstep ih =>
        refine ih.trans ?_
        rcases hstep with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hsτ : e.1 ∈ (dst e).1 :=
            td.mem_trailOf_iff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).1, Relation.EqvGen.refl _⟩
          have hv : td.apexPos e.1.1 ∈ td.trailVerts (dst e).1 :=
            Finset.mem_biUnion.mpr ⟨e.1, hsτ, Finset.mem_union_left _ (by simp [inEdge])⟩
          have h1 : compNode (Sum.inl (src e)) ∈ trailComps (dst e).1 (dst e).2 :=
            htrailComps_covers (dst e).1 (dst e).2 (td.apexPos e.1.1) hv
          have h2 : compNode (Sum.inr (dst e)) ∈ trailComps (dst e).1 (dst e).2 := by
            rw [htrailComps_eq_pair (dst e).1 (dst e).2]; exact Finset.mem_insert_self _ _
          exact hSameTrailReach (dst e).1 (dst e).2 _ _ h1 h2
        · have hsτ : e.1 ∈ (dst e).1 :=
            td.mem_trailOf_iff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).1, Relation.EqvGen.refl _⟩
          have hv : td.apexPos e.1.1 ∈ td.trailVerts (dst e).1 :=
            Finset.mem_biUnion.mpr ⟨e.1, hsτ, Finset.mem_union_left _ (by simp [inEdge])⟩
          have h1 : compNode (Sum.inl (src e)) ∈ trailComps (dst e).1 (dst e).2 :=
            htrailComps_covers (dst e).1 (dst e).2 (td.apexPos e.1.1) hv
          have h2 : compNode (Sum.inr (dst e)) ∈ trailComps (dst e).1 (dst e).2 := by
            rw [htrailComps_eq_pair (dst e).1 (dst e).2]; exact Finset.mem_insert_self _ _
          exact hSameTrailReach (dst e).1 (dst e).2 _ _ h2 h1
    intro K₁ hK₁ K₂ hK₂
    rcases Finset.mem_image.mp hK₁ with ⟨⟨o₁, ho₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hK₂ with ⟨⟨o₂, ho₂⟩, _, rfl⟩
    rcases Finset.mem_image.mp ho₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp ho₂ with ⟨v₂, hv₂, rfl⟩
    rcases Finset.mem_biUnion.mp hv₁ with ⟨τ₁, hτ₁, hv₁τ⟩
    rcases Finset.mem_biUnion.mp hv₂ with ⟨τ₂, hτ₂, hv₂τ⟩
    have h1 := hSameTrailReach τ₁ hτ₁ _ (ep1 τ₁) (htrailComps_covers τ₁ hτ₁ v₁ hv₁τ) (by rw [htrailComps_eq_pair τ₁ hτ₁]; exact Finset.mem_insert_self _ _)
    have h2 := hSameTrailReach τ₂ hτ₂ (ep1 τ₂) _ (by rw [htrailComps_eq_pair τ₂ hτ₂]; exact Finset.mem_insert_self _ _) (htrailComps_covers τ₂ hτ₂ v₂ hv₂τ)
    have hmid := hbip_to_adjC (Sum.inr ⟨τ₁, hτ₁⟩) (Sum.inr ⟨τ₂, hτ₂⟩) (hBipConn _ _)
    exact (h1.trans hmid).trans h2
  have hCD_le : C_D.card ≤ Z_tr.card + 1 :=
    connected_card_le_edges_add_one C_D Z_tr ep1 ep2 hConnCD
  -- Step 6: Combine `hWBR`, `hMrank`, `hArank`, `hCD_le`, and `J_tr.card = k + Z_tr.card`!
  have hJtr_split : J_tr.card = k + Z_tr.card := by
    have hdisj : Disjoint (J_tr ∩ td.pathTrails) Z_tr := by
      rw [Finset.disjoint_left]; intro τ h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have hunion : (J_tr ∩ td.pathTrails) ∪ Z_tr = J_tr := by
      ext τ; simp only [Z_tr, pathTrails, cycleTrails, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hτ
        have hτt := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1
        by_cases hne : (τ.image td.inEdge ∩ td.Estart).Nonempty
        · exact Or.inl ⟨hτ, hτt, hne⟩
        · exact Or.inr ⟨hτ, hτt, hne⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hEJ_card] at hWBR
  change 2 * (J_tw.card + J_tr.card) ≤ td.d * J_tw.card + 2 + 2 * M.rank at hWBR
  change A.rank + C_D.card = Vis.card at hArank
  omega

/-! ### Part 4: Pure Twin-Paired Trades (`b = 0`, All `q ≥ 4`) -/

/-- Helper: every vertex `v ∈ vertsOf E \ td.X` lies in `trailVerts τ` for some `τ ∈ td.trails`. -/
lemma mem_verts_sdiff_X_in_trails {v : V} (hv : v ∈ vertsOf E \ td.X) :
    ∃ τ ∈ td.trails, v ∈ td.trailVerts τ := by
  rcases Finset.mem_sdiff.mp hv with ⟨hvE, hvnotX⟩
  rcases mem_vertsOf_iff.mp hvE with ⟨e, heE, hve⟩
  rw [← td.hT₁.2.1] at heE
  rcases Finset.mem_biUnion.mp heE with ⟨A, hAT1, heA⟩
  have hAtwin : A ∈ td.twinPairs.image Prod.fst := by
    by_contra hnot
    exact hvnotX (Finset.mem_biUnion.mpr ⟨A, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hAT1, hnot⟩),
      (mem_cliqueEdges_iff.mp heA).1 hve⟩)
  rcases Finset.mem_image.mp hAtwin with ⟨t, ht, rfl⟩
  have hvA : v ∈ t.1 := (mem_cliqueEdges_iff.mp heA).1 hve
  rw [(td.apexPos_spec ht).2.2.2, Finset.mem_insert] at hvA
  rcases hvA with rfl | hvB
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [td.body_card ht]; have := td.hq; omega : 0 < (body t).card)
    have hs : (t, w) ∈ td.slots := td.mem_slots_iff.mpr ⟨ht, hw⟩
    exact ⟨td.trailOf (t, w), Finset.mem_image_of_mem _ hs,
      Finset.mem_biUnion.mpr ⟨(t, w), td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩,
        Finset.mem_union_left _ (by simp [inEdge])⟩⟩
  · have hs : (t, v) ∈ td.slots := td.mem_slots_iff.mpr ⟨ht, hvB⟩
    exact ⟨td.trailOf (t, v), Finset.mem_image_of_mem _ hs,
      Finset.mem_biUnion.mpr ⟨(t, v), td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩,
        Finset.mem_union_left _ (by simp [inEdge])⟩⟩

/-- Connectivity lemma: for any free twin `t₀ ∈ td.freeTwins`, let `B_comp` be the blocks of
`compTwins t₀`. If `compTrails t₀` has NO path trail AND NO fixed slot, then every edge of every
block in `B_comp` is covered on BOTH sides (`T₁` and `T₂`) exclusively by `B_comp`!
Consequently, by `td.hconn`, `B_comp = T₁ ∪ T₂` (so `b = 0` and `compTwins t₀ = td.twinPairs`)! -/
lemma free_comp_isolated_eq_all {t₀ : Finset V × Finset V} (ht₀ : t₀ ∈ td.freeTwins)
    (hNoPath : Disjoint (td.compTrails t₀) td.pathTrails)
    (hNoFixed : ∀ τ ∈ td.compTrails t₀, ∀ s ∈ τ, s ∈ td.freeSlots) :
    td.b = 0 ∧ td.compTwins t₀ = td.twinPairs ∧ td.compTrails t₀ = td.trails := by
  classical
  let J_tw := td.compTwins t₀
  let J_tr := td.compTrails t₀
  let B_J : Finset (Finset V) := J_tw.image Prod.fst ∪ J_tw.image Prod.snd
  have ht₀J : t₀ ∈ J_tw := Finset.mem_filter.mpr ⟨ht₀, Relation.ReflTransGen.refl⟩
  have hBJ_sub : B_J ⊆ T₁ ∪ T₂ := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1).1
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1).2
  -- Every block `Q₂ ∈ T₁ ∪ T₂` sharing an edge with some `Q₁ ∈ B_J` ALSO lies in `B_J`!
  have hclosed : ∀ Q₁ ∈ B_J, ∀ Q₂ ∈ T₁ ∪ T₂, ¬ Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂) → Q₂ ∈ B_J := by
    intro Q₁ hQ₁ Q₂ hQ₂ hnd
    obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hnd
    -- Helper: if `e ∈ cliqueEdges t.1` (`t ∈ J_tw`), then BOTH its `T₁`-block (`t.1`) and its `T₂`-block lie in `B_J`!
    have hboth : ∀ t ∈ J_tw, ∀ e ∈ cliqueEdges t.1 ∪ cliqueEdges t.2,
        ∀ Q ∈ T₁ ∪ T₂, e ∈ cliqueEdges Q → Q ∈ B_J := by
      intro t ht e he Q hQ heQ
      have htp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      -- Case A: `e ⊆ body t` → `e ∈ cliqueEdges t.1 ∩ cliqueEdges t.2`, so `Q ∈ {t.1, t.2} ⊆ B_J`!
      by_cases hsub : e ⊆ body t
      · have he1' : e ∈ cliqueEdges t.1 := mem_cliqueEdges_iff.mpr ⟨hsub.trans Finset.inter_subset_left, (mem_cliqueEdges_iff.mp heQ).2⟩
        have he2' : e ∈ cliqueEdges t.2 := mem_cliqueEdges_iff.mpr ⟨hsub.trans Finset.inter_subset_right, (mem_cliqueEdges_iff.mp heQ).2⟩
        rcases Finset.mem_union.mp hQ with hQ1 | hQ2
        · have hEq : Q = t.1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (td.hT₁.2.2 Q hQ1 t.1
              (Finset.mem_product.mp (Finset.mem_filter.mp htp).1).1 hne) heQ he1'
          exact hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
        · have hEq : Q = t.2 := by
            by_contra hne
            exact Finset.disjoint_left.mp (td.hT₂.2.2 Q hQ2 t.2
              (Finset.mem_product.mp (Finset.mem_filter.mp htp).1).2 hne) heQ he2'
          exact hEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
      · -- Case B: `e` is a moving edge (`inEdge (t, w)` or `outEdge (t, w)`), so its trail `τ` lies in `J_tr`!
        have hex_s : ∃ s ∈ td.slots, s.1 = t ∧ (e = td.inEdge s ∨ e = td.outEdge s) := by
          rcases Finset.mem_union.mp he with he1' | he2'
          · obtain ⟨x, hxe, hxnot⟩ := Finset.not_subset.mp hsub
            have hx_eq : x = td.apexPos t := by
              have := (mem_cliqueEdges_iff.mp he1').1 hxe
              rw [(td.apexPos_spec htp).2.2.2, Finset.mem_insert] at this; exact this.resolve_right hxnot
            subst hx_eq
            obtain ⟨a, b', hab', rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp he1').2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
            rcases hxe with rfl | rfl
            · have hbB : b' ∈ body t := by
                have := (mem_cliqueEdges_iff.mp he1').1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
                rw [(td.apexPos_spec htp).2.2.2, Finset.mem_insert] at this; exact this.resolve_left hab'.symm
              exact ⟨(t, b'), td.mem_slots_iff.mpr ⟨htp, hbB⟩, rfl, Or.inl rfl⟩
            · have haB : a ∈ body t := by
                have := (mem_cliqueEdges_iff.mp he1').1 (Finset.mem_insert_self a {td.apexPos t})
                rw [(td.apexPos_spec htp).2.2.2, Finset.mem_insert] at this; exact this.resolve_left hab'
              exact ⟨(t, a), td.mem_slots_iff.mpr ⟨htp, haB⟩, rfl, Or.inl (Finset.pair_comm _ _)⟩
          · obtain ⟨x, hxe, hxnot⟩ := Finset.not_subset.mp hsub
            have hx_eq : x = td.apexNeg t := by
              have := (mem_cliqueEdges_iff.mp he2').1 hxe
              rw [(td.apexNeg_spec htp).2.2.2, Finset.mem_insert] at this; exact this.resolve_right hxnot
            subst hx_eq
            obtain ⟨a, b', hab', rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp he2').2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
            rcases hxe with rfl | rfl
            · have hbB : b' ∈ body t := by
                have := (mem_cliqueEdges_iff.mp he2').1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
                rw [(td.apexNeg_spec htp).2.2.2, Finset.mem_insert] at this; exact this.resolve_left hab'.symm
              exact ⟨(t, b'), td.mem_slots_iff.mpr ⟨htp, hbB⟩, rfl, Or.inr rfl⟩
            · have haB : a ∈ body t := by
                have := (mem_cliqueEdges_iff.mp he2').1 (Finset.mem_insert_self a {td.apexNeg t})
                rw [(td.apexNeg_spec htp).2.2.2, Finset.mem_insert] at this; exact this.resolve_left hab'
              exact ⟨(t, a), td.mem_slots_iff.mpr ⟨htp, haB⟩, rfl, Or.inr (Finset.pair_comm _ _)⟩
        obtain ⟨s, hs, hst, hse⟩ := hex_s
        have hsf : s ∈ td.freeSlots := Finset.mem_filter.mpr ⟨hs, hst ▸ (Finset.mem_filter.mp ht).1⟩
        have hτJ : td.trailOf s ∈ J_tr := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs,
            ⟨s, Finset.mem_inter.mpr ⟨td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩, hsf⟩⟩⟩,
           (Finset.mem_filter.mp ht).2.tail ⟨s, hsf, Or.inl ⟨congrArg Sum.inl hst.symm, rfl⟩⟩⟩
        have hτCyc : td.trailOf s ∈ td.cycleTrails := Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hs, fun hne =>
            Finset.disjoint_left.mp hNoPath hτJ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs, hne⟩)⟩
        have hEqInOut := (td.cycleTrail_start_end_empty hτCyc).1
        have heIn : e ∈ (td.trailOf s).image td.inEdge := by
          rcases hse with rfl | rfl
          · exact Finset.mem_image_of_mem _ (td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩)
          · rw [hEqInOut]; exact Finset.mem_image_of_mem _ (td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩)
        have heOut : e ∈ (td.trailOf s).image td.outEdge := hEqInOut ▸ heIn
        rcases Finset.mem_union.mp hQ with hQ1 | hQ2
        · rcases Finset.mem_image.mp heIn with ⟨s', hs', rfl⟩
          have hs'f := hNoFixed _ hτJ s' hs'
          have ht'J : s'.1 ∈ J_tw := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs'f).2,
            (Finset.mem_filter.mp hτJ).2.tail ⟨s', hs'f, Or.inr ⟨congrArg Sum.inr ((td.trailOf_eq_iff (Finset.mem_filter.mp hs'f).1 hs).mpr
              (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs').2)).symm, rfl⟩⟩⟩
          have hEq : Q = s'.1.1 := by
            by_contra hne
            have ht'1 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs'f).2).1).1).1
            exact Finset.disjoint_left.mp (td.hT₁.2.2 Q hQ1 _ ht'1 hne) heQ (td.inEdge_mem_pos (Finset.mem_filter.mp hs'f).1)
          exact hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht'J)
        · rcases Finset.mem_image.mp heOut with ⟨s', hs', rfl⟩
          have hs'f := hNoFixed _ hτJ s' hs'
          have ht'J : s'.1 ∈ J_tw := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs'f).2,
            (Finset.mem_filter.mp hτJ).2.tail ⟨s', hs'f, Or.inr ⟨congrArg Sum.inr ((td.trailOf_eq_iff (Finset.mem_filter.mp hs'f).1 hs).mpr
              (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs').2)).symm, rfl⟩⟩⟩
          have hEq : Q = s'.1.2 := by
            by_contra hne
            have ht'2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs'f).2).1).1).2
            exact Finset.disjoint_left.mp (td.hT₂.2.2 Q hQ2 _ ht'2 hne) heQ (td.outEdge_mem_neg (Finset.mem_filter.mp hs'f).1)
          exact hEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht'J)
    rcases Finset.mem_union.mp hQ₁ with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      exact hboth t ht e (Finset.mem_union_left _ he1) Q₂ hQ₂ he2
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      exact hboth t ht e (Finset.mem_union_right _ he1) Q₂ hQ₂ he2
  -- By `td.hconn`, EVERY `Q ∈ T₁ ∪ T₂` is reachable from `t₀.1 ∈ B_J`, hence lies in `B_J`!
  have hall_BJ : T₁ ∪ T₂ ⊆ B_J := by
    intro Q hQ
    have ht0_mem : t₀.1 ∈ B_J := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht₀J)
    have hr := td.hconn t₀.1 (hBJ_sub ht0_mem) Q hQ
    induction hr with
    | refl => exact ht0_mem
    | tail _ hadj ih => exact hclosed _ (ih hadj.1) _ hadj.2.1 hadj.2.2
  have hb0 : td.b = 0 := by
    rw [b, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hAR1
    have hA_BJ := hall_BJ (Finset.mem_union_left _ (Finset.mem_sdiff.mp hAR1).1)
    rcases Finset.mem_union.mp hA_BJ with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      exact (Finset.mem_sdiff.mp hAR1).2 (Finset.mem_image_of_mem _ (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1)
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      have ht2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1).2
      exact Finset.disjoint_left.mp td.hdisj (Finset.mem_sdiff.mp hAR1).1 ht2
  have hJtw_eq : J_tw = td.twinPairs := by
    refine Finset.Subset.antisymm (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1) ?_
    intro t ht
    have ht1T1 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    have hmem := hall_BJ (Finset.mem_union_left _ ht1T1)
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t', ht', heq⟩
      have hteq : t' = t := Prod.ext heq (td.twin_partner_unique_left (Finset.mem_filter.mp (Finset.mem_filter.mp ht').1).1 (heq ▸ ht))
      exact hteq ▸ ht'
    · rcases Finset.mem_image.mp h2 with ⟨t', ht', heq⟩
      have ht'2 := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht').1).1).1).2
      exact absurd (heq ▸ ht'2) (Finset.disjoint_left.mp td.hdisj ht1T1)
  have hJtr_eq : J_tr = td.trails := by
    refine Finset.Subset.antisymm (fun τ hτ => (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1) ?_
    intro τ hτ
    obtain ⟨s, hs⟩ := td.trails_nonempty hτ
    have hss := td.trails_sub_slots hτ hs
    have htJ : s.1 ∈ J_tw := hJtw_eq ▸ (td.mem_slots_iff.mp hss).1
    have hsf : s ∈ td.freeSlots := Finset.mem_filter.mpr ⟨hss, (Finset.mem_filter.mp htJ).1⟩
    have hτeq : td.trailOf s = τ := by
      rcases Finset.mem_image.mp hτ with ⟨s', hs', rfl⟩
      exact (td.trailOf_eq_iff hss hs').mpr (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs).2)
    rw [← hτeq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hτeq ▸ hτ,
      ⟨s, Finset.mem_inter.mpr ⟨td.mem_trailOf_iff.mpr ⟨hss, Relation.EqvGen.refl _⟩, hsf⟩⟩⟩,
      (Finset.mem_filter.mp htJ).2.tail ⟨s, hsf, Or.inl ⟨rfl, rfl⟩⟩⟩
  exact ⟨hb0, hJtw_eq, hJtr_eq⟩

/-- **Pure Twin-Paired Sharp Lower Bound (`b = 0`, All `q ≥ 4`):**
Every simple edge-connected pure twin-paired closed `K_q`-trade satisfies `2 * |V(E)| ≤ L + 4`,
hence `q * |V(E)| ≤ |E| + 2 * q`! -/
theorem pure_twin_paired_bound (hb : td.b = 0) :
    2 * (vertsOf E).card ≤ td.L + 4 := by
  classical
  have hR1 : td.R₁ = ∅ := Finset.card_eq_zero.mp hb
  have hR2 : td.R₂ = ∅ := Finset.card_eq_zero.mp (td.card_R₂_eq_b.trans hb)
  have hX : td.X = ∅ := by simp [X, hR1, hR2]
  have hFreeAll : td.freeTwins = td.twinPairs := by
    ext t; simp only [freeTwins, isFree, isFixed, hX, Finset.notMem_empty, and_self, not_false_eq_true, Finset.mem_filter, and_true]
  have hm_pos : 0 < td.m := by have := td.card_T₁_eq_m_add_b; have := td.hne.card_pos; omega
  obtain ⟨t₀, ht₀p⟩ := Finset.card_pos.mp hm_pos
  have ht₀ : t₀ ∈ td.freeTwins := hFreeAll ▸ ht₀p
  have hPathEmpty : td.pathTrails = ∅ := Finset.card_eq_zero.mp (by rw [td.pathTrails_card, P, Estart, Eneg, hR2]; simp)
  have hFreeSlotsAll : td.freeSlots = td.slots := by
    ext s; simp only [freeSlots, hFreeAll, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hs => (td.mem_slots_iff.mp hs).1
  obtain ⟨_, hTwEq, hTrEq⟩ := td.free_comp_isolated_eq_all ht₀ (by rw [hPathEmpty]; exact Finset.disjoint_empty_right _)
    (fun τ hτ s hs => hFreeSlotsAll ▸ td.trails_sub_slots (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hs)
  have hrank := td.free_comp_rank_bound ht₀
  dsimp only at hrank
  rw [hTwEq, hTrEq, hPathEmpty, Finset.inter_empty, Finset.card_empty, add_zero] at hrank
  have hVis_card : (td.compVisSyms td.trails).card = (vertsOf E).card := by
    have hVcov : td.trails.biUnion td.trailVerts = vertsOf E := by
      refine Finset.Subset.antisymm ?_ ?_
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨τ, hτ, hvτ⟩
        rcases Finset.mem_biUnion.mp hvτ with ⟨s, hs, hvs⟩
        have hss := td.trails_sub_slots hτ hs
        rcases Finset.mem_union.mp hvs with h1 | h2
        · exact mem_vertsOf_iff.mpr ⟨td.inEdge s, td.inEdge_mem_E hss, h1⟩
        · exact mem_vertsOf_iff.mpr ⟨td.outEdge s, td.outEdge_mem_E hss, h2⟩
      · intro v hv
        have hv' : v ∈ vertsOf E \ td.X := by rw [hX, Finset.sdiff_empty]; exact hv
        obtain ⟨τ, hτ, hvτ⟩ := td.mem_verts_sdiff_X_in_trails hv'
        exact Finset.mem_biUnion.mpr ⟨τ, hτ, hvτ⟩
    rw [compVisSyms, hVcov]
    have hsym_eq : ∀ v, td.sym v = some v := fun v => by simp [sym, hX]
    calc ((vertsOf E).image td.sym).card = ((vertsOf E).image Option.some).card := by
          congr 1; exact Finset.image_congr fun v _ => hsym_eq v
      _ = (vertsOf E).card := Finset.card_image_of_injective _ (Option.some_injective V)
  rw [hVis_card] at hrank
  exact hrank

theorem pure_twin_paired_edge_bound (hb : td.b = 0) :
    q * (vertsOf E).card ≤ E.card + 2 * q := by
  have h1 := td.pure_twin_paired_bound hb
  have h2 := td.two_mul_edge_card
  rw [hb, mul_zero, add_zero] at h2
  have h3 : 2 * (q * (vertsOf E).card) ≤ 2 * (E.card + 2 * q) := by nlinarith
  omega

/-! ### Part 5: Mixed Trades (`b > 0`) — Trail Groups, Rank Surplus, Mod-`d` Equation, and `B_*` Bound -/

/-- When `b > 0`, every free component sees the contracted symbol `none` (`*` = `X`)! -/
lemma free_comp_sees_none (hb : 0 < td.b) {t₀ : Finset V × Finset V} (ht₀ : t₀ ∈ td.freeTwins) :
    none ∈ td.compVisSyms (td.compTrails t₀) := by
  classical
  by_contra hnot
  have hNoPath : Disjoint (td.compTrails t₀) td.pathTrails := by
    rw [Finset.disjoint_left]; intro τ hτ hp
    have hstMem : td.startEdge τ ∈ τ.image td.inEdge :=
      (Finset.mem_inter.mp (by rw [(td.startEdge_spec hp).1]; simp)).1
    rcases Finset.mem_image.mp hstMem with ⟨s, hs, hse⟩
    have hstSub : td.inEdge s ⊆ td.X := by
      rw [hse]
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hp).2).1 with ⟨B, hBR2, heB⟩
      exact (mem_cliqueEdges_iff.mp heB).1.trans fun v hv => Finset.mem_biUnion.mpr ⟨B, Finset.mem_union_right _ hBR2, hv⟩
    have ha : td.apexPos s.1 ∈ td.inEdge s := by simp [inEdge]
    have hsym : td.sym (td.apexPos s.1) = none := by simp [sym, hstSub ha]
    exact hnot (hsym ▸ Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
      ⟨τ, hτ, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ ha⟩⟩))
  have hNoFixed : ∀ τ ∈ td.compTrails t₀, ∀ s ∈ τ, s ∈ td.freeSlots := by
    intro τ hτ s hs
    by_contra hnf
    have hss := td.trails_sub_slots (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hs
    have hfix : td.isFixed s.1 := by
      by_contra hnotf
      exact hnf (Finset.mem_filter.mpr ⟨hss, Finset.mem_filter.mpr ⟨(td.mem_slots_iff.mp hss).1, hnotf⟩⟩)
    have hsym : td.sym (td.apexPos s.1) = none := by simp [sym, hfix.1]
    exact hnot (hsym ▸ Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
      ⟨τ, hτ, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ (by simp [inEdge])⟩⟩))
  have hb0 := (td.free_comp_isolated_eq_all ht₀ hNoPath hNoFixed).1
  omega

/-- The partition of `td.trails` into trail groups: each free component `compTrails t` together
with each singleton `{τ}` for fixed-only trails `τ ∈ td.fixedTrails`. -/
noncomputable def trailGroups : Finset (Finset (Finset ((Finset V × Finset V) × V))) :=
  td.freeTwins.image td.compTrails ∪ td.fixedTrails.image singleton

lemma trailGroups_sub_trails {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups) :
    g ⊆ td.trails := by
  classical
  rcases Finset.mem_union.mp hg with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    intro τ hτ; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1
  · rcases Finset.mem_image.mp h2 with ⟨τ, hτ, rfl⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hτ).1

lemma trailGroups_nonempty {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups) :
    g.Nonempty := by
  classical
  rcases Finset.mem_union.mp hg with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
    have htp := (Finset.mem_filter.mp ht).1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [td.body_card htp]; have := td.hq; omega : 0 < (body t).card)
    have hs : (t, w) ∈ td.slots := td.mem_slots_iff.mpr ⟨htp, hw⟩
    have hsf : (t, w) ∈ td.freeSlots := Finset.mem_filter.mpr ⟨hs, ht⟩
    refine ⟨td.trailOf (t, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs,
      ⟨(t, w), Finset.mem_inter.mpr ⟨td.mem_trailOf_iff.mpr ⟨hs, Relation.EqvGen.refl _⟩, hsf⟩⟩⟩,
      Relation.ReflTransGen.single ⟨(t, w), hsf, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
  · rcases Finset.mem_image.mp h2 with ⟨τ, _, rfl⟩
    exact Finset.singleton_nonempty τ

lemma trailGroups_pairwise_disjoint :
    Set.PairwiseDisjoint (td.trailGroups : Set (Finset (Finset ((Finset V × Finset V) × V)))) id := by
  classical
  intro g₁ h1 g₂ h2 hne
  rw [Finset.mem_coe] at h1 h2
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]; intro τ hτ1 hτ2
  apply hne
  rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
  · rcases Finset.mem_image.mp h1a with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h2a with ⟨t₂, _, rfl⟩
    have hr12 : Relation.ReflTransGen td.ftAdj (Sum.inl t₁) (Sum.inl t₂) :=
      (Finset.mem_filter.mp hτ1).2.trans (td.ftReach_symm (Finset.mem_filter.mp hτ2).2)
    ext τ'; simp only [compTrails, Finset.mem_filter]
    exact ⟨fun ⟨h, hr⟩ => ⟨h, (td.ftReach_symm hr12).trans hr⟩, fun ⟨h, hr⟩ => ⟨h, hr12.trans hr⟩⟩
  · rcases Finset.mem_image.mp h1a with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2b with ⟨τ₂, hτ₂, rfl⟩
    rw [Finset.mem_singleton] at hτ2; subst hτ2
    exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hτ1).1).2 (Finset.mem_filter.mp hτ₂).2
  · rcases Finset.mem_image.mp h1b with ⟨τ₁, hτ₁, rfl⟩
    rcases Finset.mem_image.mp h2a with ⟨_, _, rfl⟩
    rw [Finset.mem_singleton] at hτ1; subst hτ1
    exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hτ2).1).2 (Finset.mem_filter.mp hτ₁).2
  · rcases Finset.mem_image.mp h1b with ⟨τ₁, _, rfl⟩
    rcases Finset.mem_image.mp h2b with ⟨τ₂, _, rfl⟩
    rw [Finset.mem_singleton] at hτ1 hτ2; rw [← hτ1, hτ2]

lemma trailGroups_biUnion_eq_trails : td.trailGroups.biUnion id = td.trails := by
  classical
  ext τ
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨g, hg, hτ⟩; exact td.trailGroups_sub_trails hg hτ
  · intro hτ
    by_cases hfr : (τ ∩ td.freeSlots).Nonempty
    · obtain ⟨s, hs⟩ := hfr
      rcases Finset.mem_inter.mp hs with ⟨hsτ, hsf⟩
      have hτeq : td.trailOf s = τ := by
        rcases Finset.mem_image.mp hτ with ⟨s', hs', rfl⟩
        exact (td.trailOf_eq_iff (Finset.mem_filter.mp hsf).1 hs').mpr
          (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hsτ).2)
      refine ⟨td.compTrails s.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hsf).2), ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hτ, ⟨s, hs⟩⟩,
        Relation.ReflTransGen.single ⟨s, hsf, Or.inl ⟨rfl, congrArg Sum.inr hτeq.symm⟩⟩⟩
    · exact ⟨{τ}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hτ, hfr⟩)), by simp⟩

/-- **Unified Per-Group Rank Surplus (`b > 0`, All `q ≥ 4`):**
For EVERY trail group `g ∈ td.trailGroups` (whether a free component, fixed-only path, or
fixed-only cycle):
  `2 * |V(g) \ X| + 2 * k(g) + F(g) ≤ L(g) + 2`! -/
theorem group_rank_surplus (hb : 0 < td.b)
    {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups) :
    2 * (g.biUnion td.trailVerts \ td.X).card +
    2 * (g ∩ td.pathTrails).card +
    (g.biUnion id ∩ td.fixedSlots).card ≤
    (g.biUnion id).card + 2 := by
  classical
  rcases Finset.mem_union.mp hg with hfree | hfix
  · -- Free component `g = td.compTrails t₀`:
    rcases Finset.mem_image.mp hfree with ⟨t₀, ht₀, rfl⟩
    have hrank := td.free_comp_rank_bound ht₀
    have hnone := td.free_comp_sees_none hb ht₀
    -- `|(compVisSyms g)| = |(g.biUnion trailVerts \ X)| + 1`!
    have hVis_eq : (td.compVisSyms (td.compTrails t₀)).card =
        ((td.compTrails t₀).biUnion td.trailVerts \ td.X).card + 1 := by
      have hpart : td.compVisSyms (td.compTrails t₀) =
          insert none (((td.compTrails t₀).biUnion td.trailVerts \ td.X).image Option.some) := by
        ext o
        simp only [compVisSyms, Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro ⟨v, hv, rfl⟩
          by_cases hvX : v ∈ td.X
          · left; simp [sym, hvX]
          · right; exact ⟨v, ⟨hv, hvX⟩, by simp [sym, hvX]⟩
        · rintro (rfl | ⟨v, ⟨hv, hvX⟩, rfl⟩)
          · exact Finset.mem_image.mp hnone
          · exact ⟨v, hv, by simp [sym, hvX]⟩
      rw [hpart, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective V)]
    -- Split `g.biUnion id` into free slots (count `d * (compTwins t₀).card`) + fixed slots!
    have hfree_eq : (td.compTrails t₀).biUnion id ∩ td.freeSlots =
        td.freeSlots.filter (fun s => s.1 ∈ td.compTwins t₀) := by
      ext s
      simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq, Finset.mem_filter]
      constructor
      · rintro ⟨⟨τ, hτ, hsτ⟩, hsf⟩
        have hτeq : td.trailOf s = τ := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 with ⟨s', hs', rfl⟩
          exact (td.trailOf_eq_iff (Finset.mem_filter.mp hsf).1 hs').mpr
            (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hsτ).2)
        exact ⟨hsf, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsf).2,
          (Finset.mem_filter.mp hτ).2.tail ⟨s, hsf, Or.inr ⟨congrArg Sum.inr hτeq.symm, rfl⟩⟩⟩⟩
      · rintro ⟨hsf, htJ⟩
        have hss := (Finset.mem_filter.mp hsf).1
        have hτJ : td.trailOf s ∈ td.compTrails t₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hss,
            ⟨s, Finset.mem_inter.mpr ⟨td.mem_trailOf_iff.mpr ⟨hss, Relation.EqvGen.refl _⟩, hsf⟩⟩⟩,
           (Finset.mem_filter.mp htJ).2.tail ⟨s, hsf, Or.inl ⟨rfl, rfl⟩⟩⟩
        exact ⟨⟨td.trailOf s, hτJ, td.mem_trailOf_iff.mpr ⟨hss, Relation.EqvGen.refl _⟩⟩, hsf⟩
    have hfree_card : ((td.compTrails t₀).biUnion id ∩ td.freeSlots).card = td.d * (td.compTwins t₀).card := by
      rw [hfree_eq]
      have hbi : td.freeSlots.filter (fun s => s.1 ∈ td.compTwins t₀) =
          (td.compTwins t₀).biUnion (fun t => (body t).image (fun w => (t, w))) := by
        ext ⟨t, w⟩
        simp only [freeSlots, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, mem_slots_iff]
        constructor
        · rintro ⟨⟨⟨_, hw⟩, _⟩, htJ⟩; exact ⟨t, htJ, w, hw, rfl⟩
        · rintro ⟨t', ht'J, w', hw', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have htFree := (Finset.mem_filter.mp ht'J).1
          exact ⟨⟨⟨(Finset.mem_filter.mp htFree).1, hw'⟩, htFree⟩, ht'J⟩
      rw [hbi, Finset.card_biUnion]
      · calc ∑ t ∈ td.compTwins t₀, ((body t).image (fun w => (t, w))).card
            = ∑ _t ∈ td.compTwins t₀, td.d := Finset.sum_congr rfl fun t ht => by
                have htp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
                rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), td.body_card htp, d]
          _ = td.d * (td.compTwins t₀).card := by simp [mul_comm]
      · intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro s h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    have hsplit : ((td.compTrails t₀).biUnion id).card =
        ((td.compTrails t₀).biUnion id ∩ td.freeSlots).card +
        ((td.compTrails t₀).biUnion id ∩ td.fixedSlots).card := by
      have hd : Disjoint ((td.compTrails t₀).biUnion id ∩ td.freeSlots)
          ((td.compTrails t₀).biUnion id ∩ td.fixedSlots) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have hu : ((td.compTrails t₀).biUnion id ∩ td.freeSlots) ∪
          ((td.compTrails t₀).biUnion id ∩ td.fixedSlots) = (td.compTrails t₀).biUnion id := by
        ext s; simp only [Finset.mem_union, Finset.mem_inter, freeSlots, fixedSlots, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
        · intro hs
          rcases Finset.mem_biUnion.mp hs with ⟨τ, hτ, hsτ⟩
          have hss := td.trails_sub_slots (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hsτ
          by_cases htf : s.1 ∈ td.freeTwins
          · exact Or.inl ⟨hs, hss, htf⟩
          · exact Or.inr ⟨hs, hss, htf⟩
      rw [← Finset.card_union_of_disjoint hd, hu]
    dsimp only at hrank
    rw [hVis_eq] at hrank
    omega
  · -- Fixed-only trail `g = {τ}`: every slot of `τ` is fixed!
    rcases Finset.mem_image.mp hfix with ⟨τ, hτfix, rfl⟩
    have hτt := (Finset.mem_filter.mp hτfix).1
    have hnoFree := (Finset.mem_filter.mp hτfix).2
    have hτ_all_fixed : τ ⊆ td.fixedSlots := fun s hs =>
      Finset.mem_filter.mpr ⟨td.trails_sub_slots hτt hs, fun hf =>
        hnoFree ⟨s, Finset.mem_inter.mpr ⟨hs, Finset.mem_filter.mpr ⟨td.trails_sub_slots hτt hs, hf⟩⟩⟩⟩
    have hbi_eq : ({τ} : Finset _).biUnion id = τ := by simp
    have hfix_eq : ({τ} : Finset _).biUnion id ∩ td.fixedSlots = τ := by
      rw [hbi_eq, Finset.inter_eq_left.mpr hτ_all_fixed]
    have hV_eq : ({τ} : Finset _).biUnion td.trailVerts = td.trailVerts τ := by simp
    rw [hfix_eq, hbi_eq, hV_eq]
    -- Along a fixed-only trail, every step `s` replaces `apexPos s.1 ∈ X` by `apexNeg s.1 ∈ X`,
    -- leaving `s.2` UNCHANGED! So `inEdge s \ X` is CONSTANT across `s ∈ τ` (size ≤ 1)!
    have hstep_fix : ∀ s ∈ τ, td.apexPos s.1 ∈ td.X ∧ td.apexNeg s.1 ∈ td.X := by
      intro s hs
      have hss := td.trails_sub_slots hτt hs
      have hnf := (Finset.mem_filter.mp (hτ_all_fixed hs)).2
      by_contra hnot
      exact hnf (Finset.mem_filter.mpr ⟨(td.mem_slots_iff.mp hss).1, hnot⟩)
    have hsdiff_const : ∀ s₁ ∈ τ, ∀ s₂ ∈ τ, td.inEdge s₁ \ td.X = td.inEdge s₂ \ td.X := by
      have hstep_eq : ∀ s ∈ τ, td.inEdge s \ td.X = td.outEdge s \ td.X := by
        intro s hs
        have hfx := hstep_fix s hs
        ext x; simp only [Finset.mem_sdiff, inEdge, outEdge, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hnotX⟩
          · exact absurd hfx.1 hnotX
          · exact ⟨Or.inr rfl, hnotX⟩
        · rintro ⟨rfl | rfl, hnotX⟩
          · exact absurd hfx.2 hnotX
          · exact ⟨Or.inr rfl, hnotX⟩
      intro s₁ hs₁ s₂ hs₂
      have hsame : td.sameTrail s₁ s₂ := by
        rcases Finset.mem_image.mp hτt with ⟨s₀, _, rfl⟩
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hs₁).2)
          (td.mem_trailOf_iff.mp hs₂).2
      have hgen : ∀ a b, td.sameTrail a b → a ∈ τ → b ∈ τ → td.inEdge a \ td.X = td.inEdge b \ td.X := by
        intro a b hab
        induction hab with
        | rel x y hst => intro hx _; rw [hstep_eq x hx, hst.2.2]
        | refl _ => intro _ _; rfl
        | symm _ _ _ ih => intro ha hb; exact (ih hb ha).symm
        | trans x y z hxy _ ih1 ih2 =>
          intro hx hz
          have hy : y ∈ τ := by
            rcases Finset.mem_image.mp hτt with ⟨s₀, _, rfl⟩
            exact td.mem_trailOf_iff.mpr
              ⟨(td.sameTrail_mem_slots_iff hxy).mp (td.mem_trailOf_iff.mp hx).1,
               Relation.EqvGen.trans _ _ _ (td.mem_trailOf_iff.mp hx).2 hxy⟩
          exact (ih1 hx hy).trans (ih2 hy hz)
      exact hgen s₁ s₂ hsame hs₁ hs₂
    by_cases hp : τ ∈ td.pathTrails
    · -- Fixed-only path: `k = 1`, `startEdge τ ⊆ X`, so `trailVerts τ \ X = ∅`!
      have hstMem : td.startEdge τ ∈ τ.image td.inEdge :=
        (Finset.mem_inter.mp (by rw [(td.startEdge_spec hp).1]; simp)).1
      rcases Finset.mem_image.mp hstMem with ⟨s₀, hs₀, hse⟩
      have hs0X : td.inEdge s₀ \ td.X = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset, hse]
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hp).2).1 with ⟨B, hBR2, heB⟩
        exact (mem_cliqueEdges_iff.mp heB).1.trans fun v hv => Finset.mem_biUnion.mpr ⟨B, Finset.mem_union_right _ hBR2, hv⟩
      have hV0 : td.trailVerts τ \ td.X = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvτ, hvnotX⟩
        rcases Finset.mem_biUnion.mp hvτ with ⟨s, hs, hvs⟩
        have hfx := hstep_fix s hs
        have hvsIn : v ∈ td.inEdge s \ td.X := by
          refine Finset.mem_sdiff.mpr ⟨?_, hvnotX⟩
          rcases Finset.mem_union.mp hvs with h1 | h2
          · exact h1
          · simp only [outEdge, Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl
            · exact absurd hfx.2 hvnotX
            · simp [inEdge]
        rw [hsdiff_const s hs s₀ hs₀, hs0X] at hvsIn
        exact Finset.notMem_empty v hvsIn
      have hk1 : ({τ} ∩ td.pathTrails).card = 1 := by
        rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hp), Finset.card_singleton]
      rw [hV0, Finset.card_empty, hk1]; omega
    · -- Fixed-only cycle: `k = 0`, and `|trailVerts τ \ X| ≤ 1`!
      obtain ⟨s₀, hs₀⟩ := td.trails_nonempty hτt
      have hVsub : td.trailVerts τ \ td.X ⊆ {s₀.2} := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvτ, hvnotX⟩
        rcases Finset.mem_biUnion.mp hvτ with ⟨s, hs, hvs⟩
        have hfx := hstep_fix s hs
        have hvsIn : v ∈ td.inEdge s \ td.X := by
          refine Finset.mem_sdiff.mpr ⟨?_, hvnotX⟩
          rcases Finset.mem_union.mp hvs with h1 | h2
          · exact h1
          · simp only [outEdge, Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl
            · exact absurd hfx.2 hvnotX
            · simp [inEdge]
        rw [hsdiff_const s hs s₀ hs₀] at hvsIn
        have hfx0 := hstep_fix s₀ hs₀
        rcases Finset.mem_sdiff.mp hvsIn with ⟨hv0, hv0notX⟩
        simp only [inEdge, Finset.mem_insert, Finset.mem_singleton] at hv0
        rcases hv0 with rfl | rfl
        · exact absurd hfx0.1 hv0notX
        · simp
      have hVle1 : (td.trailVerts τ \ td.X).card ≤ 1 := (Finset.card_le_card hVsub).trans (by simp)
      have hk0 : ({τ} ∩ td.pathTrails).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro τ' hτ'; rcases Finset.mem_inter.mp hτ' with ⟨h1, h2⟩
        rw [Finset.mem_singleton] at h1; exact hp (h1 ▸ h2)
      rw [hk0]; omega

/-- **Unified Per-Group Mod-`d` Endpoint Vector Equation (All `q ≥ 4`):**
In `V → ZMod td.d`, for EVERY trail group `g ∈ td.trailGroups` and EVERY vertex `x : V`:
  `∑ τ ∈ g ∩ pathTrails, ((if x ∈ startEdge τ then 1 else 0) - (if x ∈ endEdge τ then 1 else 0))`
  `= ∑ s ∈ g.biUnion id ∩ fixedSlots, ((if apexPos s.1 = x then 1 else 0) - (if apexNeg s.1 = x then 1 else 0))`! -/
theorem group_mod_d_eq {g : Finset (Finset ((Finset V × Finset V) × V))} (hg : g ∈ td.trailGroups)
    (x : V) :
    (∑ τ ∈ g ∩ td.pathTrails,
      ((if x ∈ td.startEdge τ then (1 : ZMod td.d) else 0) -
       (if x ∈ td.endEdge τ then 1 else 0))) =
    (∑ s ∈ g.biUnion id ∩ td.fixedSlots,
      ((if td.apexPos s.1 = x then (1 : ZMod td.d) else 0) -
       (if td.apexNeg s.1 = x then 1 else 0))) := by
  classical
  let f : V → ZMod td.d := fun v => if v = x then 1 else 0
  -- Sum `trail_telescope f` over all `τ ∈ g`:
  have hdisj_g : Set.PairwiseDisjoint (↑g : Set _) id :=
    td.trails_pairwise_disjoint.subset (td.trailGroups_sub_trails hg)
  have hlhs : (∑ τ ∈ g, ∑ s ∈ τ, (f (td.apexPos s.1) - f (td.apexNeg s.1))) =
      ∑ τ ∈ g ∩ td.pathTrails,
        ((if x ∈ td.startEdge τ then (1 : ZMod td.d) else 0) -
         (if x ∈ td.endEdge τ then 1 else 0)) := by
    calc (∑ τ ∈ g, ∑ s ∈ τ, (f (td.apexPos s.1) - f (td.apexNeg s.1)))
        = ∑ τ ∈ g, (if τ ∈ td.pathTrails then
            (∑ v ∈ td.startEdge τ, f v) - (∑ v ∈ td.endEdge τ, f v) else 0) :=
          Finset.sum_congr rfl fun τ hτ => td.trail_telescope f (td.trailGroups_sub_trails hg hτ)
      _ = ∑ τ ∈ g.filter (· ∈ td.pathTrails),
            ((∑ v ∈ td.startEdge τ, f v) - (∑ v ∈ td.endEdge τ, f v)) := by
          rw [Finset.sum_filter]
      _ = ∑ τ ∈ g ∩ td.pathTrails,
            ((if x ∈ td.startEdge τ then (1 : ZMod td.d) else 0) -
             (if x ∈ td.endEdge τ then 1 else 0)) := by
          have hfeq : g.filter (· ∈ td.pathTrails) = g ∩ td.pathTrails := by ext τ; simp
          rw [hfeq]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have h1 : (∑ v ∈ td.startEdge τ, f v) = if x ∈ td.startEdge τ then 1 else 0 := by
            simp [f]
          have h2 : (∑ v ∈ td.endEdge τ, f v) = if x ∈ td.endEdge τ then 1 else 0 := by
            simp [f]
          rw [h1, h2]
  have hbi_g : (∑ τ ∈ g, ∑ s ∈ τ, (f (td.apexPos s.1) - f (td.apexNeg s.1))) =
      ∑ s ∈ g.biUnion id, (f (td.apexPos s.1) - f (td.apexNeg s.1)) := (Finset.sum_biUnion hdisj_g).symm
  rw [← hlhs, hbi_g]
  -- Split `g.biUnion id` into free slots + fixed slots; free slots vanish mod `d`!
  have hd_sf : Disjoint (g.biUnion id ∩ td.freeSlots) (g.biUnion id ∩ td.fixedSlots) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
  have hu_sf : (g.biUnion id ∩ td.freeSlots) ∪ (g.biUnion id ∩ td.fixedSlots) = g.biUnion id := by
    ext s; simp only [Finset.mem_union, Finset.mem_inter, freeSlots, fixedSlots, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
    · intro hs
      rcases Finset.mem_biUnion.mp hs with ⟨τ, hτ, hsτ⟩
      have hss := td.trails_sub_slots (td.trailGroups_sub_trails hg hτ) hsτ
      by_cases htf : s.1 ∈ td.freeTwins
      · exact Or.inl ⟨hs, hss, htf⟩
      · exact Or.inr ⟨hs, hss, htf⟩
  rw [← hu_sf, Finset.sum_union hd_sf]
  suffices hzero : (∑ s ∈ g.biUnion id ∩ td.freeSlots, (f (td.apexPos s.1) - f (td.apexNeg s.1))) = 0 by
    rw [hzero, zero_add, hu_sf]
  rcases Finset.mem_union.mp hg with hfree | hfix
  · rcases Finset.mem_image.mp hfree with ⟨t₀, _, rfl⟩
    have hbi : (td.compTrails t₀).biUnion id ∩ td.freeSlots =
        (td.compTwins t₀).biUnion (fun t => (body t).image (fun w => (t, w))) := by
      ext ⟨t, w⟩
      simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq, freeSlots, Finset.mem_filter,
        Finset.mem_image, mem_slots_iff]
      constructor
      · rintro ⟨⟨τ, hτ, hsτ⟩, ⟨⟨htp, hw⟩, htf⟩⟩
        have hss : (t, w) ∈ td.slots := td.mem_slots_iff.mpr ⟨htp, hw⟩
        have hsf : (t, w) ∈ td.freeSlots := Finset.mem_filter.mpr ⟨hss, htf⟩
        have hτeq : td.trailOf (t, w) = τ := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 with ⟨s', hs', rfl⟩
          exact (td.trailOf_eq_iff hss hs').mpr (Relation.EqvGen.symm _ _ (td.mem_trailOf_iff.mp hsτ).2)
        exact ⟨t, Finset.mem_filter.mpr ⟨htf, (Finset.mem_filter.mp hτ).2.tail ⟨(t, w), hsf, Or.inr ⟨congrArg Sum.inr hτeq.symm, rfl⟩⟩⟩, w, hw, rfl⟩
      · rintro ⟨t', ht'J, w', hw', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have htf := (Finset.mem_filter.mp ht'J).1
        have htp := (Finset.mem_filter.mp htf).1
        have hss : (t', w') ∈ td.slots := td.mem_slots_iff.mpr ⟨htp, hw'⟩
        have hsf : (t', w') ∈ td.freeSlots := Finset.mem_filter.mpr ⟨hss, htf⟩
        have hτJ : td.trailOf (t', w') ∈ td.compTrails t₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hss,
            ⟨(t', w'), Finset.mem_inter.mpr ⟨td.mem_trailOf_iff.mpr ⟨hss, Relation.EqvGen.refl _⟩, hsf⟩⟩⟩,
           (Finset.mem_filter.mp ht'J).2.tail ⟨(t', w'), hsf, Or.inl ⟨rfl, rfl⟩⟩⟩
        exact ⟨⟨td.trailOf (t', w'), hτJ, td.mem_trailOf_iff.mpr ⟨hss, Relation.EqvGen.refl _⟩⟩, ⟨⟨htp, hw'⟩, htf⟩⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_eq_zero fun t ht => ?_
      have htp := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
      dsimp only
      rw [Finset.sum_const, td.body_card htp]
      change td.d • (f (td.apexPos t) - f (td.apexNeg t)) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro s h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  · rcases Finset.mem_image.mp hfix with ⟨τ, hτfix, rfl⟩
    have hempty : ({τ} : Finset _).biUnion id ∩ td.freeSlots = ∅ := by
      simp only [Finset.singleton_biUnion, id_eq]
      exact Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hτfix).2
    rw [hempty, Finset.sum_empty]

/-- Unmarked vertices `vertsOf E \ X` are covered by the trail groups. -/
lemma verts_sdiff_X_card_le_sum_groups :
    (vertsOf E \ td.X).card ≤ ∑ g ∈ td.trailGroups, (g.biUnion td.trailVerts \ td.X).card := by
  have hcov : vertsOf E \ td.X ⊆ td.trailGroups.biUnion (fun g => g.biUnion td.trailVerts \ td.X) := by
    intro v hv
    obtain ⟨τ, hτ, hvτ⟩ := td.mem_verts_sdiff_X_in_trails hv
    rw [← td.trailGroups_biUnion_eq_trails] at hτ
    rcases Finset.mem_biUnion.mp hτ with ⟨g, hg, hτg⟩
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨τ, hτg, hvτ⟩, (Finset.mem_sdiff.mp hv).2⟩⟩
  exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le

/-- Sum of `L(g)` over all groups equals `L`, and sum of `k(g)` over all groups equals `P`! -/
lemma sum_groups_slots_eq_L : ∑ g ∈ td.trailGroups, (g.biUnion id).card = td.L := by
  have hdisj : Set.PairwiseDisjoint (↑td.trailGroups : Set _)
      (fun g : Finset (Finset ((Finset V × Finset V) × V)) => g.biUnion id) := by
    intro g₁ h1 g₂ h2 hne
    rw [Finset.mem_coe] at h1 h2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro s hs1 hs2
    rcases Finset.mem_biUnion.mp hs1 with ⟨τ₁, hτ₁, hsτ₁⟩
    rcases Finset.mem_biUnion.mp hs2 with ⟨τ₂, hτ₂, hsτ₂⟩
    have hτne : τ₁ ≠ τ₂ := fun h =>
      Finset.disjoint_left.mp (td.trailGroups_pairwise_disjoint h1 h2 hne) hτ₁ (h ▸ hτ₂)
    exact Finset.disjoint_left.mp (td.trails_pairwise_disjoint (td.trailGroups_sub_trails h1 hτ₁)
      (td.trailGroups_sub_trails h2 hτ₂) hτne) hsτ₁ hsτ₂
  rw [← Finset.card_biUnion hdisj]
  have hEq : td.trailGroups.biUnion (fun g => g.biUnion id) = td.slots := by
    rw [← td.trails_biUnion_eq_slots, ← td.trailGroups_biUnion_eq_trails]
    ext s; simp only [Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨g, hg, τ, hτ, hs⟩ => ⟨τ, ⟨g, hg, hτ⟩, hs⟩, fun ⟨τ, ⟨g, hg, hτ⟩, hs⟩ => ⟨g, hg, τ, hτ, hs⟩⟩
  rw [hEq, td.slots_card]

lemma sum_groups_paths_eq_P : ∑ g ∈ td.trailGroups, (g ∩ td.pathTrails).card = td.P := by
  have hdisj : Set.PairwiseDisjoint (↑td.trailGroups : Set _) (fun g => g ∩ td.pathTrails) :=
    fun g₁ h1 g₂ h2 hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (td.trailGroups_pairwise_disjoint h1 h2 hne)
  rw [← Finset.card_biUnion hdisj]
  have hEq : td.trailGroups.biUnion (fun g => g ∩ td.pathTrails) = td.pathTrails := by
    ext τ; simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, _, hp⟩; exact hp
    · intro hp
      have hτt : τ ∈ td.trails := (Finset.mem_filter.mp hp).1
      rw [← td.trailGroups_biUnion_eq_trails] at hτt
      rcases Finset.mem_biUnion.mp hτt with ⟨g, hg, hτg⟩
      exact ⟨g, hg, hτg, hp⟩
  rw [hEq, td.pathTrails_card]

/-! #### Singletons and the Refined Bound `2 * L ≥ 4 * |V \ X| + 2 * P + B_*` (Eq. 10) -/

/-- Vertices of `X` belonging to exactly one residual block (across both signs). -/
def singletons : Finset V :=
  td.X.filter (fun x => (td.R₁.filter (x ∈ ·)).card + (td.R₂.filter (x ∈ ·)).card = 1)

/-- Residual blocks on each side containing at least two singletons (`Bstar1`, `Bstar2`). -/
def Bstar1 : Finset (Finset V) := td.R₁.filter (fun A => 2 ≤ (A ∩ td.singletons).card)
def Bstar2 : Finset (Finset V) := td.R₂.filter (fun B => 2 ≤ (B ∩ td.singletons).card)

/-- **Refined Trail-Group Bound (`b > 0`, All `q ≥ 4`, Paper Eq. 10):**
  `4 * |V(E) \ X| + 2 * P + |Bstar1| + |Bstar2| ≤ 2 * L`! -/
theorem mixed_L_Bstar_bound (hb : 0 < td.b) :
    4 * (vertsOf E \ td.X).card + 2 * td.P + td.Bstar1.card + td.Bstar2.card ≤ 2 * td.L := by
  classical
  -- For each `A ∈ Bstar1`, pick a designated edge `e1 A ⊆ A ∩ singletons` (hence `∈ Eend = Epos \ Eneg`).
  -- For each `B ∈ Bstar2`, pick a designated edge `e2 B ⊆ B ∩ singletons` (hence `∈ Estart = Eneg \ Epos`).
  have hex_desig1 : ∀ A ∈ td.Bstar1, ∃ e ∈ td.Eend, e ⊆ A ∩ td.singletons ∧
      ∀ A' ∈ td.R₁, e ∈ cliqueEdges A' → A' = A := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAR1, h2⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (A ∩ td.singletons).card)
    have heA : ({u, v} : Finset V) ∈ cliqueEdges A :=
      pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1, huv⟩
    have huR2 : ∀ B ∈ td.R₂, u ∉ B := by
      intro B hBR2 huB
      have hc := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      have h1 : 1 ≤ (td.R₁.filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAR1, (Finset.mem_inter.mp hu).1⟩⟩
      have h2' : 1 ≤ (td.R₂.filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBR2, huB⟩⟩
      omega
    have hnotNeg : ({u, v} : Finset V) ∉ td.Eneg := by
      intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨B, hBR2, heB⟩
      exact huR2 B hBR2 ((mem_cliqueEdges_iff.mp heB).1 (by simp))
    refine ⟨{u, v}, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hAR1, heA⟩, hnotNeg⟩, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · intro A' hA' heA'
      by_contra hne
      exact Finset.disjoint_left.mp (td.hT₁.2.2 A' (Finset.mem_sdiff.mp hA').1 A (Finset.mem_sdiff.mp hAR1).1 hne) heA' heA
  have hex_desig2 : ∀ B ∈ td.Bstar2, ∃ e ∈ td.Estart, e ⊆ B ∩ td.singletons ∧
      ∀ B' ∈ td.R₂, e ∈ cliqueEdges B' → B' = B := by
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBR2, h2⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (B ∩ td.singletons).card)
    have heB : ({u, v} : Finset V) ∈ cliqueEdges B :=
      pair_mem_cliqueEdges_iff.mpr ⟨(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1, huv⟩
    have huR1 : ∀ A ∈ td.R₁, u ∉ A := by
      intro A hAR1 huA
      have hc := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      have h1 : 1 ≤ (td.R₁.filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAR1, huA⟩⟩
      have h2' : 1 ≤ (td.R₂.filter (u ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBR2, (Finset.mem_inter.mp hu).1⟩⟩
      omega
    have hnotPos : ({u, v} : Finset V) ∉ td.Epos := by
      intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨A, hAR1, heA⟩
      exact huR1 A hAR1 ((mem_cliqueEdges_iff.mp heA).1 (by simp))
    refine ⟨{u, v}, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hBR2, heB⟩, hnotPos⟩, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · intro B' hB' heB'
      by_contra hne
      exact Finset.disjoint_left.mp (td.hT₂.2.2 B' (Finset.mem_sdiff.mp hB').1 B (Finset.mem_sdiff.mp hBR2).1 hne) heB' heB
  -- Collect the sets `D1 ⊆ Eend` (size `Bstar1.card`) and `D2 ⊆ Estart` (size `Bstar2.card`) of designated edges!
  let eOf1 (A : Finset V) : Finset V := if h : A ∈ td.Bstar1 then Classical.choose (hex_desig1 A h) else ∅
  let eOf2 (B : Finset V) : Finset V := if h : B ∈ td.Bstar2 then Classical.choose (hex_desig2 B h) else ∅
  let D1 : Finset (Finset V) := td.Bstar1.image eOf1
  let D2 : Finset (Finset V) := td.Bstar2.image eOf2
  have hD1_card : D1.card = td.Bstar1.card := Finset.card_image_of_injOn fun A₁ h1 A₂ h2 heq => by
    rw [Finset.mem_coe] at h1 h2
    have hs1 := Classical.choose_spec (hex_desig1 A₁ h1)
    have hs2 := Classical.choose_spec (hex_desig1 A₂ h2)
    have heq' : Classical.choose (hex_desig1 A₁ h1) = Classical.choose (hex_desig1 A₂ h2) := by
      simpa only [eOf1, h1, h2, ↓reduceDIte] using heq
    have he1A1 : Classical.choose (hex_desig1 A₁ h1) ∈ cliqueEdges A₁ := by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hs1.1).1 with ⟨A', hA', hmem⟩
      exact (hs1.2.2 A' hA' hmem) ▸ hmem
    rw [heq'] at he1A1
    exact hs2.2.2 A₁ (Finset.mem_filter.mp h1).1 he1A1
  have hD2_card : D2.card = td.Bstar2.card := Finset.card_image_of_injOn fun B₁ h1 B₂ h2 heq => by
    rw [Finset.mem_coe] at h1 h2
    have hs1 := Classical.choose_spec (hex_desig2 B₁ h1)
    have hs2 := Classical.choose_spec (hex_desig2 B₂ h2)
    have heq' : Classical.choose (hex_desig2 B₁ h1) = Classical.choose (hex_desig2 B₂ h2) := by
      simpa only [eOf2, h1, h2, ↓reduceDIte] using heq
    have he1B1 : Classical.choose (hex_desig2 B₁ h1) ∈ cliqueEdges B₁ := by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hs1.1).1 with ⟨B', hB', hmem⟩
      exact (hs1.2.2 B' hB' hmem) ▸ hmem
    rw [heq'] at he1B1
    exact hs2.2.2 B₁ (Finset.mem_filter.mp h1).1 he1B1
  -- Crucial property of any designated edge `e ∈ D1` (resp. `D2`):
  -- (a) `e` is a 2-set of singletons belonging ONLY to one `R₁`-block (resp. `R₂`-block) and NO opposite block,
  -- (b) distinct edges in `D1` (resp. `D2`) are PAIRWISE VERTEX-DISJOINT!
  have hD1_props : (∀ e ∈ D1, e ∈ td.Eend ∧ e.card = 2 ∧
        ∀ x ∈ e, (∀ τ ∈ td.pathTrails, x ∉ td.startEdge τ) ∧
                 (∀ e' ∈ D1, x ∈ e' → e' = e)) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨A, hA, rfl⟩
    simp only [eOf1, hA, ↓reduceDIte]
    have hs := Classical.choose_spec (hex_desig1 A hA)
    have hcard2 : (Classical.choose (hex_desig1 A hA)).card = 2 := by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hs.1).1 with ⟨_, _, hcl⟩
      exact (mem_cliqueEdges_iff.mp hcl).2
    refine ⟨hs.1, hcard2, fun x hx => ⟨fun τ hτ hxst => ?_, fun e' he' hxe' => ?_⟩⟩
    · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hτ).2).1 with ⟨B, hBR2, hclB⟩
      have hxB : x ∈ B := (mem_cliqueEdges_iff.mp hclB).1 hxst
      have hxSing := (Finset.mem_inter.mp (hs.2.1 hx)).2
      have hxA := (Finset.mem_inter.mp (hs.2.1 hx)).1
      have hc := (Finset.mem_filter.mp hxSing).2
      have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, hxA⟩⟩
      have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBR2, hxB⟩⟩
      omega
    · rcases Finset.mem_image.mp he' with ⟨A', hA', rfl⟩
      simp only [eOf1, hA', ↓reduceDIte] at hxe' ⊢
      have hs' := Classical.choose_spec (hex_desig1 A' hA')
      have hxA := (Finset.mem_inter.mp (hs.2.1 hx)).1
      have hxA' := (Finset.mem_inter.mp (hs'.2.1 hxe')).1
      have hc := (Finset.mem_filter.mp (Finset.mem_inter.mp (hs.2.1 hx)).2).2
      have hAeq : A' = A := by
        by_contra hne
        have hsub : ({A', A} : Finset (Finset V)) ⊆ td.R₁.filter (x ∈ ·) := fun Q hQ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
          rcases hQ with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA').1, hxA'⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, hxA⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; omega
      subst hAeq; rfl
  have hD2_props : (∀ e ∈ D2, e ∈ td.Estart ∧ e.card = 2 ∧
        ∀ x ∈ e, (∀ τ ∈ td.pathTrails, x ∉ td.endEdge τ) ∧
                 (∀ e' ∈ D2, x ∈ e' → e' = e)) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨B, hB, rfl⟩
    simp only [eOf2, hB, ↓reduceDIte]
    have hs := Classical.choose_spec (hex_desig2 B hB)
    have hcard2 : (Classical.choose (hex_desig2 B hB)).card = 2 := by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hs.1).1 with ⟨_, _, hcl⟩
      exact (mem_cliqueEdges_iff.mp hcl).2
    refine ⟨hs.1, hcard2, fun x hx => ⟨fun τ hτ hxend => ?_, fun e' he' hxe' => ?_⟩⟩
    · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.endEdge_spec hτ).2).1 with ⟨A, hAR1, hclA⟩
      have hxA : x ∈ A := (mem_cliqueEdges_iff.mp hclA).1 hxend
      have hxSing := (Finset.mem_inter.mp (hs.2.1 hx)).2
      have hxB := (Finset.mem_inter.mp (hs.2.1 hx)).1
      have hc := (Finset.mem_filter.mp hxSing).2
      have h1 : 1 ≤ (td.R₁.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAR1, hxA⟩⟩
      have h2 : 1 ≤ (td.R₂.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, hxB⟩⟩
      omega
    · rcases Finset.mem_image.mp he' with ⟨B', hB', rfl⟩
      simp only [eOf2, hB', ↓reduceDIte] at hxe' ⊢
      have hs' := Classical.choose_spec (hex_desig2 B' hB')
      have hxB := (Finset.mem_inter.mp (hs.2.1 hx)).1
      have hxB' := (Finset.mem_inter.mp (hs'.2.1 hxe')).1
      have hc := (Finset.mem_filter.mp (Finset.mem_inter.mp (hs.2.1 hx)).2).2
      have hBeq : B' = B := by
        by_contra hne
        have hsub : ({B', B} : Finset (Finset V)) ⊆ td.R₂.filter (x ∈ ·) := fun Q hQ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
          rcases hQ with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB').1, hxB'⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, hxB⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; omega
      subst hBeq; rfl
  -- **Per-group inequality on BOTH signs:**
  -- For EVERY group `g ∈ td.trailGroups`:
  -- Let `k := (g ∩ pathTrails).card`, `F := (g.biUnion id ∩ fixedSlots).card`,
  -- `h1 := ((g ∩ pathTrails).filter (fun τ => td.endEdge τ ∈ D1)).card`,
  -- `h2 := ((g ∩ pathTrails).filter (fun τ => td.startEdge τ ∈ D2)).card`.
  -- We prove `k + h1 ≤ 2 * k + F - 2` (i.e. `h1 + 2 ≤ k + F`) AND `h2 + 2 ≤ k + F`!
  -- Wait: check `k = 0`! When `k = 0`, `h1 = h2 = 0`, and we need `2 ≤ F`!
  -- Let's check `k = 0`: if `g` is a fixed-only cycle, `F = τ.card ≥ 2` by `cycleTrail_card_ge_two`!
  -- If `g` is a free component with `k = 0`, then `F ≥ 1` by `free_comp_isolated_eq_all` (since `hb : 0 < b`!),
  -- and `F = 1` is impossible by `group_mod_d_eq` (at `x = apexPos s.1`, `1 = 0` in `ZMod d` since `d ≥ 3`)!
  -- SO IN ALL CASES `h1 + 2 ≤ k + F` AND `h2 + 2 ≤ k + F`!!
  -- Adding them gives: `h1 + h2 + 4 ≤ 2 * k + 2 * F`, AND combining with `2 * u + 2 * k + F ≤ L(g) + 2`
  -- gives `4 * u + 2 * k + h1 + h2 ≤ 2 * L(g)`!!
  have hper_group : ∀ g ∈ td.trailGroups,
      let k := (g ∩ td.pathTrails).card
      let F := (g.biUnion id ∩ td.fixedSlots).card
      let h1 := ((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ D1)).card
      let h2 := ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ D2)).card
      h1 + 2 ≤ k + F ∧ h2 + 2 ≤ k + F := by
    intro g hg k F h1 h2
    have h1_le_k : h1 ≤ k := Finset.card_le_card (Finset.filter_subset _ _)
    have h2_le_k : h2 ≤ k := Finset.card_le_card (Finset.filter_subset _ _)
    -- First show `k = 0 → 2 ≤ F` (using `cycleTrail_card_ge_two` + `free_comp_isolated_eq_all` + `group_mod_d_eq`)!
    have hk0_F2 : k = 0 → 2 ≤ F := by
      intro hk0
      have hgP_empty : g ∩ td.pathTrails = ∅ := Finset.card_eq_zero.mp hk0
      have hF_ge1 : 1 ≤ F := by
        rcases Finset.mem_union.mp hg with hfree | hfix
        · rcases Finset.mem_image.mp hfree with ⟨t₀, ht₀, rfl⟩
          by_contra hF0
          have hEmpty : (td.compTrails t₀).biUnion id ∩ td.fixedSlots = ∅ := Finset.card_eq_zero.mp (by omega)
          have hNoFixed : ∀ τ ∈ td.compTrails t₀, ∀ s ∈ τ, s ∈ td.freeSlots := by
            intro τ hτ s hs
            by_contra hnf
            have hss := td.trails_sub_slots (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1 hs
            have hfixs : s ∈ td.fixedSlots := Finset.mem_filter.mpr ⟨hss, fun hf =>
              hnf (Finset.mem_filter.mpr ⟨hss, hf⟩)⟩
            exact Finset.notMem_empty s (hEmpty ▸ Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨τ, hτ, hs⟩, hfixs⟩)
          have hNoPath : Disjoint (td.compTrails t₀) td.pathTrails := Finset.disjoint_iff_inter_eq_empty.mpr hgP_empty
          have hb0 := (td.free_comp_isolated_eq_all ht₀ hNoPath hNoFixed).1
          omega
        · rcases Finset.mem_image.mp hfix with ⟨τ, hτfix, rfl⟩
          have hτt := (Finset.mem_filter.mp hτfix).1
          have hτcyc : τ ∈ td.cycleTrails := Finset.mem_filter.mpr ⟨hτt, fun hne => by
            have hp : τ ∈ td.pathTrails := Finset.mem_filter.mpr ⟨hτt, hne⟩
            exact Finset.notMem_empty τ (hgP_empty ▸ Finset.mem_inter.mpr ⟨Finset.mem_singleton_self τ, hp⟩)⟩
          have hτ_all_fix : ({τ} : Finset _).biUnion id ∩ td.fixedSlots = τ := by
            simp only [Finset.singleton_biUnion, id_eq]
            refine Finset.inter_eq_left.mpr fun s hs => Finset.mem_filter.mpr ⟨td.trails_sub_slots hτt hs, fun hf =>
              (Finset.mem_filter.mp hτfix).2 ⟨s, Finset.mem_inter.mpr ⟨hs, Finset.mem_filter.mpr ⟨td.trails_sub_slots hτt hs, hf⟩⟩⟩⟩
          have h2 := td.cycleTrail_card_ge_two hτcyc
          change (({τ} : Finset _).biUnion id ∩ td.fixedSlots).card ≥ 1
          rw [hτ_all_fix]; omega
      by_contra hlt2
      have hF1 : F = 1 := by omega
      obtain ⟨s₀, hs₀eq⟩ := Finset.card_eq_one.mp hF1
      have hs₀mem : s₀ ∈ td.fixedSlots := (Finset.mem_inter.mp (by rw [hs₀eq]; simp)).2
      have htp := (td.mem_slots_iff.mp (Finset.mem_filter.mp hs₀mem).1).1
      have hne := td.apexPos_ne_apexNeg htp
      have hmod := td.group_mod_d_eq hg (td.apexPos s₀.1)
      rw [hgP_empty, Finset.sum_empty, hs₀eq, Finset.sum_singleton] at hmod
      simp only [↓reduceIte, hne.symm, sub_zero] at hmod
      have : Fact (1 < td.d) := ⟨by have := td.hd_ge3; omega⟩
      have h10 : (1 : ZMod td.d) = 0 := hmod.symm
      have hval := congrArg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one] at hval
      omega
    -- Generic check for `h_side` (applied to `D1` with `endEdge` and symmetrically to `D2` with `startEdge`):
    have hside_check : ∀ (S_des : Finset (Finset ((Finset V × Finset V) × V)))
        (sign_pos : Bool),
        S_des ⊆ g ∩ td.pathTrails →
        (∀ τ ∈ S_des, (if sign_pos then td.startEdge τ else td.endEdge τ).card = 2 ∧
          ∀ x ∈ (if sign_pos then td.startEdge τ else td.endEdge τ),
            (∀ τ' ∈ g ∩ td.pathTrails, x ∉ (if sign_pos then td.endEdge τ' else td.startEdge τ')) ∧
            (∀ τ' ∈ S_des, x ∈ (if sign_pos then td.startEdge τ' else td.endEdge τ') → τ' = τ)) →
        S_des.card + 2 ≤ k + F := by
      intro S_des sign_pos hSsub hSprop
      by_cases hF2 : 2 ≤ F
      · have hle : S_des.card ≤ k := Finset.card_le_card hSsub
        omega
      · by_cases hS0 : S_des.card = 0
        · by_cases hk0 : k = 0
          · have := hk0_F2 hk0; omega
          · by_cases hk1 : k = 1
            · -- `k = 1`, `S_des = 0`: need `F ≥ 1`! Since `startEdge τ ≠ endEdge τ` (`Disjoint Estart Eend`), `F = 0` fails mod `d`!
              obtain ⟨τ₀, hτ₀eq⟩ := Finset.card_eq_one.mp hk1
              have hτ₀p : τ₀ ∈ td.pathTrails := (Finset.mem_inter.mp (by rw [hτ₀eq]; simp)).2
              have hne_se : td.startEdge τ₀ ≠ td.endEdge τ₀ := fun h =>
                (Finset.mem_sdiff.mp (td.startEdge_spec hτ₀p).2).2
                  (h ▸ (Finset.mem_sdiff.mp (td.endEdge_spec hτ₀p).2).1)
              have hcard_s : (td.startEdge τ₀).card = 2 := by
                rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hτ₀p).2).1 with ⟨_, _, hcl⟩
                exact (mem_cliqueEdges_iff.mp hcl).2
              have hcard_e : (td.endEdge τ₀).card = 2 := by
                rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.endEdge_spec hτ₀p).2).1 with ⟨_, _, hcl⟩
                exact (mem_cliqueEdges_iff.mp hcl).2
              have hnotSub : ¬ (td.startEdge τ₀ ⊆ td.endEdge τ₀) := fun hsub =>
                hne_se (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_s, hcard_e]))
              obtain ⟨x, hxs, hxne⟩ := Finset.not_subset.mp hnotSub
              by_contra hF0
              have hFempty : g.biUnion id ∩ td.fixedSlots = ∅ := Finset.card_eq_zero.mp (by omega)
              have hmod := td.group_mod_d_eq hg x
              rw [hτ₀eq, Finset.sum_singleton, hFempty, Finset.sum_empty] at hmod
              simp only [hxs, hxne, ↓reduceIte, sub_zero] at hmod
              have : Fact (1 < td.d) := ⟨by have := td.hd_ge3; omega⟩
              have hval := congrArg ZMod.val hmod
              rw [ZMod.val_zero, ZMod.val_one] at hval
              omega
            · omega
        · -- `S_des.card ≥ 1` and `F ≤ 1`!
          -- Count all `2 * S_des.card` distinct singleton vertices in `U_des := S_des.biUnion (edge_of τ)`:
          let edgeOf := fun τ => if sign_pos then td.startEdge τ else td.endEdge τ
          let oppOf := fun τ => if sign_pos then td.endEdge τ else td.startEdge τ
          let U_des := S_des.biUnion edgeOf
          have hUcard : U_des.card = 2 * S_des.card := by
            rw [Finset.card_biUnion]
            · calc ∑ τ ∈ S_des, (edgeOf τ).card = ∑ _τ ∈ S_des, 2 :=
                    Finset.sum_congr rfl fun τ hτ => (hSprop τ hτ).1
                _ = 2 * S_des.card := by simp [mul_comm]
            · intro τ₁ h1 τ₂ h2 hne
              rw [Finset.mem_coe] at h1 h2
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact hne (((hSprop τ₁ h1).2 x hx1).2 τ₂ h2 hx2).symm
          -- Case `F = 0`: every `x ∈ U_des` occurs `≡ 0 (mod d)` times in `{edgeOf τ | τ ∈ g ∩ pathTrails}`
          -- (since `x ∉ oppOf τ'` for all `τ'`), and occurs at least once (in its `S_des` edge!),
          -- hence occurs `≥ d` times in `edgeOf` across `g ∩ pathTrails`!
          -- Summing over `x ∈ U_des` (each `edgeOf τ` has size `2`): `d * (2 * S_des.card) ≤ 2 * k`,
          -- so `k ≥ d * S_des.card ≥ 3 * S_des.card ≥ S_des.card + 2`!
          by_cases hF0 : F = 0
          · have hFempty : g.biUnion id ∩ td.fixedSlots = ∅ := Finset.card_eq_zero.mp hF0
            have hdeg_ge_d : ∀ x ∈ U_des, td.d ≤ ((g ∩ td.pathTrails).filter (fun τ => x ∈ edgeOf τ)).card := by
              intro x hxU
              rcases Finset.mem_biUnion.mp hxU with ⟨τ₀, hτ₀, hxτ₀⟩
              have hmod := td.group_mod_d_eq hg x
              rw [hFempty, Finset.sum_empty] at hmod
              have hopp0 : ∀ τ' ∈ g ∩ td.pathTrails, x ∉ oppOf τ' := ((hSprop τ₀ hτ₀).2 x hxτ₀).1
              have hsum_eq : (((g ∩ td.pathTrails).filter (fun τ => x ∈ edgeOf τ)).card : ZMod td.d) = 0 := by
                cases sign_pos
                · -- `sign_pos = false`: `edgeOf = endEdge`, `oppOf = startEdge`!
                  have hs : (∑ τ ∈ g ∩ td.pathTrails, ((if x ∈ td.startEdge τ then (1 : ZMod td.d) else 0) -
                      (if x ∈ td.endEdge τ then 1 else 0))) =
                      -(((g ∩ td.pathTrails).filter (fun τ => x ∈ td.endEdge τ)).card : ZMod td.d) := by
                    rw [Finset.sum_sub_distrib,
                      Finset.sum_eq_zero (fun τ hτ => by
                        have hnot : x ∉ td.startEdge τ := by simpa [oppOf] using hopp0 τ hτ
                        simp [hnot]),
                      zero_sub, Finset.sum_boole]
                  rw [hs, neg_eq_zero] at hmod; exact hmod
                · -- `sign_pos = true`: `edgeOf = startEdge`, `oppOf = endEdge`!
                  have hzero : (∑ τ ∈ g ∩ td.pathTrails, if x ∈ td.endEdge τ then (1 : ZMod td.d) else 0) = 0 :=
                    Finset.sum_eq_zero fun τ hτ => by
                      have hnot : x ∉ td.endEdge τ := by simpa [oppOf] using hopp0 τ hτ
                      simp [hnot]
                  have hs : (∑ τ ∈ g ∩ td.pathTrails, ((if x ∈ td.startEdge τ then (1 : ZMod td.d) else 0) -
                      (if x ∈ td.endEdge τ then 1 else 0))) =
                      (((g ∩ td.pathTrails).filter (fun τ => x ∈ td.startEdge τ)).card : ZMod td.d) := by
                    rw [Finset.sum_sub_distrib, hzero, sub_zero, Finset.sum_boole]
                  rw [hs] at hmod; exact hmod
              have hdvd : td.d ∣ ((g ∩ td.pathTrails).filter (fun τ => x ∈ edgeOf τ)).card :=
                (ZMod.natCast_eq_zero_iff _ _).mp hsum_eq
              have hpos : 0 < ((g ∩ td.pathTrails).filter (fun τ => x ∈ edgeOf τ)).card :=
                Finset.card_pos.mpr ⟨τ₀, Finset.mem_filter.mpr ⟨hSsub hτ₀, hxτ₀⟩⟩
              exact Nat.le_of_dvd hpos hdvd
            -- Double-count pairs `(x, τ) ∈ U_des × (g ∩ pathTrails)` with `x ∈ edgeOf τ`!
            have hdc : td.d * U_des.card ≤ 2 * k := by
              calc td.d * U_des.card = ∑ _x ∈ U_des, td.d := by simp [mul_comm]
                _ ≤ ∑ x ∈ U_des, ((g ∩ td.pathTrails).filter (fun τ => x ∈ edgeOf τ)).card :=
                    Finset.sum_le_sum hdeg_ge_d
                _ = ∑ x ∈ U_des, ∑ τ ∈ g ∩ td.pathTrails, if x ∈ edgeOf τ then 1 else 0 :=
                    Finset.sum_congr rfl fun _ _ => by rw [Finset.card_filter]
                _ = ∑ τ ∈ g ∩ td.pathTrails, ∑ x ∈ U_des, if x ∈ edgeOf τ then 1 else 0 := Finset.sum_comm
                _ ≤ ∑ _τ ∈ g ∩ td.pathTrails, 2 := Finset.sum_le_sum fun τ hτ => by
                    rw [← Finset.card_filter]
                    have hsub : U_des.filter (· ∈ edgeOf τ) ⊆ edgeOf τ := fun x hx => (Finset.mem_filter.mp hx).2
                    have hcard2 : (edgeOf τ).card = 2 := by
                      have hτp := (Finset.mem_inter.mp hτ).2
                      cases sign_pos
                      · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.endEdge_spec hτp).2).1 with ⟨_, _, hcl⟩
                        exact (mem_cliqueEdges_iff.mp hcl).2
                      · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (td.startEdge_spec hτp).2).1 with ⟨_, _, hcl⟩
                        exact (mem_cliqueEdges_iff.mp hcl).2
                    exact (Finset.card_le_card hsub).trans hcard2.le
                _ = 2 * k := by simp [k, mul_comm]
            have hd3 := td.hd_ge3
            have hSpos : 1 ≤ S_des.card := by omega
            nlinarith
          · -- Case `F = 1`: we need `S_des.card + 1 ≤ k`, i.e., `S_des.card < k`!
            -- Suppose for contradiction `S_des.card = k`, so `S_des = g ∩ pathTrails`!
            have hF1 : F = 1 := by omega
            have hSleK : S_des.card ≤ k := Finset.card_le_card hSsub
            by_contra hlt
            have hSeqK : S_des.card = k := by omega
            have hSeq : S_des = g ∩ td.pathTrails := Finset.eq_of_subset_of_card_le hSsub hSeqK.ge
            -- Every `x ∈ U_des` (size `2 * k ≥ 2`) occurs EXACTLY ONCE in `edgeOf` across `S_des = g ∩ pathTrails`
            -- and `0` times in `oppOf`! So `±1 = (if apexPos s₀ = x then 1 else 0) - (if apexNeg s₀ = x then 1 else 0)`
            -- in `ZMod d` for EVERY `x ∈ U_des`!
            -- Since `d ≥ 3`, `1 ≠ -1` in `ZMod d`, so at most ONE `x ∈ U_des` can match the `+1` (or `-1`) coordinate of `s₀`!
            obtain ⟨s₀, hs₀eq⟩ := Finset.card_eq_one.mp hF1
            have h2U : 2 ≤ U_des.card := by omega
            obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < U_des.card)
            have hx_val : ∀ x ∈ U_des,
                (if sign_pos then (1 : ZMod td.d) else -1) =
                (if td.apexPos s₀.1 = x then (1 : ZMod td.d) else 0) -
                (if td.apexNeg s₀.1 = x then 1 else 0) := by
              intro x hxU
              rcases Finset.mem_biUnion.mp hxU with ⟨τ₀, hτ₀, hxτ₀⟩
              have hmod := td.group_mod_d_eq hg x
              rw [hs₀eq, Finset.sum_singleton, ← hSeq] at hmod
              have hopp0 : ∀ τ' ∈ S_des, x ∉ oppOf τ' := fun τ' hτ' => ((hSprop τ₀ hτ₀).2 x hxτ₀).1 τ' (hSeq ▸ hτ')
              have honly : ∀ τ' ∈ S_des, τ' ≠ τ₀ → x ∉ edgeOf τ' := fun τ' hτ' hne hmem =>
                hne (((hSprop τ₀ hτ₀).2 x hxτ₀).2 τ' hτ' hmem)
              rw [Finset.sum_eq_single τ₀] at hmod
              · cases sign_pos
                · simp only [edgeOf, oppOf, Bool.false_eq_true, ↓reduceIte] at hxτ₀ hopp0 ⊢
                  simpa [hxτ₀, hopp0 τ₀ hτ₀] using hmod
                · simp only [edgeOf, oppOf, ↓reduceIte] at hxτ₀ hopp0 ⊢
                  simpa [hxτ₀, hopp0 τ₀ hτ₀] using hmod
              · intro τ' hτ' hne
                cases sign_pos
                · simp only [edgeOf, oppOf, Bool.false_eq_true, ↓reduceIte] at hopp0 honly
                  simp [honly τ' hτ' hne, hopp0 τ' hτ']
                · simp only [edgeOf, oppOf, ↓reduceIte] at hopp0 honly
                  simp [honly τ' hτ' hne, hopp0 τ' hτ']
              · intro hnot; exact absurd hτ₀ hnot
            have : Fact (1 < td.d) := ⟨by have := td.hd_ge3; omega⟩
            have h1_ne_neg1 : (1 : ZMod td.d) ≠ -1 := by
              intro h
              have h20 : ((2 : ℕ) : ZMod td.d) = 0 := by
                have hsum : (1 : ZMod td.d) + 1 = 0 := by
                  calc (1 : ZMod td.d) + 1 = (-1) + 1 := by rw [← h]
                    _ = 0 := by ring
                exact (by norm_num : ((2 : ℕ) : ZMod td.d) = (1 : ZMod td.d) + 1).trans hsum
              have hdvd := (ZMod.natCast_eq_zero_iff 2 td.d).mp h20
              have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
              have := td.hd_ge3; omega
            have h1_ne_0 : (1 : ZMod td.d) ≠ 0 := by
              intro h; have hval := congrArg ZMod.val h
              rw [ZMod.val_zero, ZMod.val_one] at hval; omega
            have hforce_eq : ∀ x ∈ U_des, x = (if sign_pos then td.apexPos s₀.1 else td.apexNeg s₀.1) := by
              intro x hxU
              have hv := hx_val x hxU
              cases sign_pos
              · simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
                by_cases h1 : td.apexPos s₀.1 = x <;> by_cases h2 : td.apexNeg s₀.1 = x
                · simp [h1, h2] at hv
                · simp [h1, h2] at hv; exact absurd hv.symm h1_ne_neg1
                · exact h2.symm
                · simp [h1, h2] at hv
              · simp only [↓reduceIte] at hv ⊢
                by_cases h1 : td.apexPos s₀.1 = x <;> by_cases h2 : td.apexNeg s₀.1 = x
                · simp [h1, h2] at hv
                · exact h1.symm
                · simp [h1, h2] at hv; exact absurd hv h1_ne_neg1
                · simp [h1, h2] at hv
            exact hx12 ((hforce_eq x₁ hx₁).trans (hforce_eq x₂ hx₂).symm)
    constructor
    · refine hside_check ((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ D1)) false (Finset.filter_subset _ _) ?_
      intro τ hτ
      have hD := hD1_props (td.endEdge τ) (Finset.mem_filter.mp hτ).2
      refine ⟨hD.2.1, fun x hx => ⟨fun τ' hτ' => (hD.2.2 x hx).1 τ' (Finset.mem_inter.mp hτ').2, fun τ' hτ' hx' => ?_⟩⟩
      have heq := (hD.2.2 x hx).2 (td.endEdge τ') (Finset.mem_filter.mp hτ').2 hx'
      exact td.endEdge_bij.2.1 (Finset.mem_inter.mp (Finset.mem_filter.mp hτ').1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 heq
    · refine hside_check ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ D2)) true (Finset.filter_subset _ _) ?_
      intro τ hτ
      have hD := hD2_props (td.startEdge τ) (Finset.mem_filter.mp hτ).2
      refine ⟨hD.2.1, fun x hx => ⟨fun τ' hτ' => (hD.2.2 x hx).1 τ' (Finset.mem_inter.mp hτ').2, fun τ' hτ' hx' => ?_⟩⟩
      have heq := (hD.2.2 x hx).2 (td.startEdge τ') (Finset.mem_filter.mp hτ').2 hx'
      exact td.startEdge_bij.2.1 (Finset.mem_inter.mp (Finset.mem_filter.mp hτ').1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp hτ).1).2 heq
  -- Sum over all `g ∈ td.trailGroups`!
  have hsum_h1 : (∑ g ∈ td.trailGroups, ((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ D1)).card) = D1.card := by
    have hdisj : Set.PairwiseDisjoint (↑td.trailGroups : Set _)
        (fun g => (g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ D1)) :=
      fun g₁ h1 g₂ h2 hne => Disjoint.mono ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
        ((Finset.filter_subset _ _).trans Finset.inter_subset_left) (td.trailGroups_pairwise_disjoint h1 h2 hne)
    rw [← Finset.card_biUnion hdisj]
    have hEq : td.trailGroups.biUnion (fun g => (g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ D1)) =
        td.pathTrails.filter (fun τ => td.endEdge τ ∈ D1) := by
      ext τ; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, ⟨_, hp⟩, hd⟩; exact ⟨hp, hd⟩
      · rintro ⟨hp, hd⟩
        have hτt := (Finset.mem_filter.mp hp).1
        rw [← td.trailGroups_biUnion_eq_trails] at hτt
        rcases Finset.mem_biUnion.mp hτt with ⟨g, hg, hτg⟩
        exact ⟨g, hg, ⟨hτg, hp⟩, hd⟩
    rw [hEq]
    refine Finset.card_bij (fun τ _ => td.endEdge τ) (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h1 _ h2 h => td.endEdge_bij.2.1 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)
      (fun e he => ?_)
    obtain ⟨τ, hτp, rfl⟩ := td.endEdge_bij.2.2 (hD1_props e he).1
    exact ⟨τ, Finset.mem_filter.mpr ⟨hτp, he⟩, rfl⟩
  have hsum_h2 : (∑ g ∈ td.trailGroups, ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ D2)).card) = D2.card := by
    have hdisj : Set.PairwiseDisjoint (↑td.trailGroups : Set _)
        (fun g => (g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ D2)) :=
      fun g₁ h1 g₂ h2 hne => Disjoint.mono ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
        ((Finset.filter_subset _ _).trans Finset.inter_subset_left) (td.trailGroups_pairwise_disjoint h1 h2 hne)
    rw [← Finset.card_biUnion hdisj]
    have hEq : td.trailGroups.biUnion (fun g => (g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ D2)) =
        td.pathTrails.filter (fun τ => td.startEdge τ ∈ D2) := by
      ext τ; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, ⟨_, hp⟩, hd⟩; exact ⟨hp, hd⟩
      · rintro ⟨hp, hd⟩
        have hτt := (Finset.mem_filter.mp hp).1
        rw [← td.trailGroups_biUnion_eq_trails] at hτt
        rcases Finset.mem_biUnion.mp hτt with ⟨g, hg, hτg⟩
        exact ⟨g, hg, ⟨hτg, hp⟩, hd⟩
    rw [hEq]
    refine Finset.card_bij (fun τ _ => td.startEdge τ) (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h1 _ h2 h => td.startEdge_bij.2.1 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 h)
      (fun e he => ?_)
    obtain ⟨τ, hτp, rfl⟩ := td.startEdge_bij.2.2 (hD2_props e he).1
    exact ⟨τ, Finset.mem_filter.mpr ⟨hτp, he⟩, rfl⟩
  have hper_comb : ∀ g ∈ td.trailGroups,
      4 * (g.biUnion td.trailVerts \ td.X).card +
      2 * (g ∩ td.pathTrails).card +
      ((g ∩ td.pathTrails).filter (fun τ => td.endEdge τ ∈ D1)).card +
      ((g ∩ td.pathTrails).filter (fun τ => td.startEdge τ ∈ D2)).card ≤
      2 * (g.biUnion id).card := by
    intro g hg
    have hsur := td.group_rank_surplus hb hg
    obtain ⟨hb1, hb2⟩ := hper_group g hg
    omega
  have hsum_all := Finset.sum_le_sum hper_comb
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  rw [td.sum_groups_paths_eq_P, td.sum_groups_slots_eq_L, hsum_h1, hsum_h2, hD1_card, hD2_card] at hsum_all
  have hVcov := td.verts_sdiff_X_card_le_sum_groups
  omega

end TradeData

end ClosedTradeStructure

end DKPAbsorberBarrier.TradeTrailsAndRank

end
