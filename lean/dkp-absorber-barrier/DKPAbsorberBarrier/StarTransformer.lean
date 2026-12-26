module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.RankAndUpperBound
public import DKPAbsorberBarrier.UpperBase
public import Mathlib.Tactic

/-!
# Depth-`ℓ` Bipartite-Line-Graph Star Transformers for All `q ≥ 4` (Construction 5.1)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Constructs the explicit depth-`ℓ` bipartite-line-graph star transformer `T(q, ℓ)` for every
`q ≥ 4` and `ℓ ≥ 2`, using a flat (non-dependent) encoding of the `d`-regular bipartite graph
`D(d, ℓ)` (`d = q - 1`), and proves:
- Two edge-disjoint `K_q`-decompositions for `T ∪ star(u)` and `T ∪ star(v)`,
- Root independence (`R = {u, v} ∪ L_leaves`),
- `HasRooted2Density E_T R (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1))`, i.e., `m_2(T, R) ≤ q + 1 / (2(ℓ - 1))`.
-/

@[expose] public section

namespace DKPAbsorberBarrier.StarTransformer

open Finset RankAndUpperBound UpperBase
open scoped Classical

/-- Flat node descriptor for the two depth-`ℓ` trees in `D(d, ℓ)`:
`(c, k, i, f)` where `c : Fin 2` is the tree index, `k : Fin (ℓ + 1)` is depth,
`i : Fin d` is the root branch (canonical `0` at `k = 0`), and `f : Fin (ℓ - 1) → Fin (d - 1)`
stores the child steps at depths `1..k-1` (canonical `0` at indices `≥ k - 1`). -/
abbrev DNode (d ℓ : ℕ) := Fin 2 × Fin (ℓ + 1) × Fin d × (Fin (ℓ - 1) → Fin (d - 1))

/-- Predicate selecting canonical valid nodes of `D(d, ℓ)`. -/
def isValidNode {d ℓ : ℕ} (z : DNode d ℓ) : Prop :=
  (z.2.1.1 = 0 → z.2.2.1.1 = 0 ∧ ∀ t : Fin (ℓ - 1), (z.2.2.2 t).1 = 0) ∧
  (0 < z.2.1.1 → ∀ t : Fin (ℓ - 1), z.2.1.1 - 1 ≤ t.1 → (z.2.2.2 t).1 = 0)

/-- Finite set of all valid vertices of `D(d, ℓ)`. -/
noncomputable def validNodes (d ℓ : ℕ) : Finset (DNode d ℓ) :=
  Finset.univ.filter isValidNode

/-- Number of leaves per tree `M(d, ℓ) = d * (d - 1)^(ℓ - 1)`. -/
def numLeaves (d ℓ : ℕ) : ℕ := d * (d - 1) ^ (ℓ - 1)

/-- Canonical bijection between leaf descriptors and `Fin (numLeaves d ℓ)`. -/
noncomputable def leafEquiv (d ℓ : ℕ) :
    (Fin d × (Fin (ℓ - 1) → Fin (d - 1))) ≃ Fin (numLeaves d ℓ) :=
  (Fintype.equivFin _).trans (Fin.castOrderIso (by
    simp [numLeaves, Fintype.card_prod, Fintype.card_fin])).toEquiv

/-- Tree edge descriptor: `(c, k, i, f)` with `k : Fin ℓ` and `f t = 0` for `t ≥ k`. -/
abbrev TreeEdge (d ℓ : ℕ) :=
  { p : Fin 2 × Fin ℓ × Fin d × (Fin (ℓ - 1) → Fin (d - 1)) //
    ∀ t : Fin (ℓ - 1), p.2.1.1 ≤ t.1 → (p.2.2.2 t).1 = 0 }

/-- Edge type of `D(d, ℓ)`: tree edges `Sum.inl` plus cyclic cross edges `Sum.inr`. -/
abbrev DEdge (d ℓ : ℕ) := TreeEdge d ℓ ⊕ (Fin (numLeaves d ℓ) × Fin (d - 1))

/-- Vertex type of the star transformer `T(q, ℓ)`:
`Sum.inl 0, Sum.inl 1` are the star centers, and `Sum.inr e` are the edge-vertices of `D(q - 1, ℓ)`. -/
abbrev StarVert (q ℓ : ℕ) := Fin 2 ⊕ DEdge (q - 1) ℓ

/-- Bipartition color `Fin 2` of a vertex of `D(d, ℓ)`: `(c + k) % 2`. -/
def dNodeColor {d ℓ : ℕ} (z : DNode d ℓ) : Fin 2 :=
  ⟨(z.1.1 + z.2.1.1) % 2, Nat.mod_lt _ (by decide)⟩

/-- Canonical zero root of tree `c`. -/
def treeRoot {d ℓ : ℕ} (hd : 3 ≤ d) (c : Fin 2) : DNode d ℓ :=
  (c, ⟨0, Nat.zero_lt_succ ℓ⟩, ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)

/-- Canonical zero step function `Fin (ℓ - 1) → Fin (d - 1)`. -/
def zeroSteps {d ℓ : ℕ} (hd : 3 ≤ d) : Fin (ℓ - 1) → Fin (d - 1) :=
  fun _ => ⟨0, by omega⟩

/-- First endpoint of `e : DEdge d ℓ` (parent node for tree edge; tree-0 leaf for cross edge). -/
noncomputable def dEdgeEnd0 {d ℓ : ℕ} (hd : 3 ≤ d) (e : DEdge d ℓ) : DNode d ℓ :=
  match e with
  | Sum.inl ⟨(c, k, i, f), _⟩ =>
    if k.1 = 0 then treeRoot hd c
    else (c, Fin.castSucc k, i, fun t => if t.1 + 1 < k.1 then f t else ⟨0, by omega⟩)
  | Sum.inr (a, _) =>
    let lf := (leafEquiv d ℓ).symm a
    (0, Fin.last ℓ, lf.1, lf.2)

/-- Second endpoint of `e : DEdge d ℓ` (child node for tree edge; tree-1 leaf for cross edge). -/
noncomputable def dEdgeEnd1 {d ℓ : ℕ} (hd : 3 ≤ d) (e : DEdge d ℓ) : DNode d ℓ :=
  match e with
  | Sum.inl ⟨(c, k, i, f), _⟩ => (c, k.succ, i, f)
  | Sum.inr (a, s) =>
    let hMpos : 0 < numLeaves d ℓ := by
      dsimp only [numLeaves]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
    let b : Fin (numLeaves d ℓ) := ⟨(a.1 + s.1) % numLeaves d ℓ, Nat.mod_lt _ hMpos⟩
    let lf := (leafEquiv d ℓ).symm b
    (1, Fin.last ℓ, lf.1, lf.2)

lemma dEdgeEnds_valid {d ℓ : ℕ} (hd : 3 ≤ d) (_hℓ : 2 ≤ ℓ) (e : DEdge d ℓ) :
    dEdgeEnd0 hd e ∈ validNodes d ℓ ∧ dEdgeEnd1 hd e ∈ validNodes d ℓ := by
  simp only [validNodes, Finset.mem_filter, Finset.mem_univ, true_and, isValidNode]
  cases e with
  | inl t =>
    rcases t with ⟨⟨c, k, i, f⟩, hf⟩
    constructor
    · dsimp only [dEdgeEnd0]
      split_ifs with hk0
      · exact ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun hpos => by simp [treeRoot] at hpos⟩
      · refine ⟨fun h0 => by simp at h0; omega, fun _ t ht => ?_⟩
        simp only [Fin.val_castSucc] at ht
        have hnot : ¬ (t.1 + 1 < k.1) := by omega
        simp [hnot]
    · dsimp only [dEdgeEnd1]
      refine ⟨fun h0 => by simp at h0, fun _ t ht => ?_⟩
      simp only [Fin.val_succ] at ht
      exact hf t (by dsimp only; omega)
  | inr p =>
    rcases p with ⟨a, s⟩
    constructor
    · dsimp only [dEdgeEnd0]
      exact ⟨fun h0 => by simp at h0; omega, fun _ t ht => by simp at ht; have := t.2; omega⟩
    · dsimp only [dEdgeEnd1]
      exact ⟨fun h0 => by simp at h0; omega, fun _ t ht => by simp at ht; have := t.2; omega⟩

lemma dEdgeEnds_opp_color {d ℓ : ℕ} (hd : 3 ≤ d) (e : DEdge d ℓ) :
    dNodeColor (dEdgeEnd0 hd e) ≠ dNodeColor (dEdgeEnd1 hd e) := by
  cases e with
  | inl t =>
    rcases t with ⟨⟨c, k, i, f⟩, _⟩
    dsimp only [dEdgeEnd0, dEdgeEnd1, dNodeColor]
    split_ifs with hk0
    · intro heq; have := congrArg Fin.val heq; simp [treeRoot, hk0] at this; omega
    · intro heq; have := congrArg Fin.val heq; simp at this; omega
  | inr p =>
    dsimp only [dEdgeEnd0, dEdgeEnd1, dNodeColor]
    intro heq; have := congrArg Fin.val heq; simp at this; omega

/-- Simplicity of `D(d, ℓ)`: no two distinct edges have the same unordered pair of endpoints. -/
lemma dEdges_simple {d ℓ : ℕ} (hd : 3 ≤ d) (_hℓ : 2 ≤ ℓ) {e₁ e₂ : DEdge d ℓ}
    (h : ({dEdgeEnd0 hd e₁, dEdgeEnd1 hd e₁} : Finset (DNode d ℓ)) =
         {dEdgeEnd0 hd e₂, dEdgeEnd1 hd e₂}) : e₁ = e₂ := by
  have hM_gt : d - 1 < numLeaves d ℓ := by
    dsimp only [numLeaves]
    have hpow : 0 < (d - 1) ^ (ℓ - 1) := pow_pos (by omega) _
    have hge : d ≤ d * (d - 1) ^ (ℓ - 1) := Nat.le_mul_of_pos_right d hpow
    omega
  have htree_c : ∀ (t : TreeEdge d ℓ),
      (dEdgeEnd0 hd (Sum.inl t)).1 = t.1.1 ∧ (dEdgeEnd1 hd (Sum.inl t)).1 = t.1.1 ∧
      (dEdgeEnd0 hd (Sum.inl t)).2.1.1 = t.1.2.1.1 ∧ (dEdgeEnd1 hd (Sum.inl t)).2.1.1 = t.1.2.1.1 + 1 := by
    rintro ⟨⟨c, k, i, f⟩, _⟩
    dsimp only [dEdgeEnd0, dEdgeEnd1]
    split_ifs with hk0
    · exact ⟨rfl, rfl, by simp [treeRoot, hk0], rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  rw [pair_eq_pair_iff] at h
  cases e₁ with
  | inl t₁ =>
    cases e₂ with
    | inl t₂ =>
      rcases h with ⟨_, h1⟩ | ⟨h01, h10⟩
      · rcases t₁ with ⟨⟨c₁, k₁, i₁, f₁⟩, hf₁⟩
        rcases t₂ with ⟨⟨c₂, k₂, i₂, f₂⟩, hf₂⟩
        dsimp only [dEdgeEnd1] at h1
        have hc : c₁ = c₂ := congrArg Prod.fst h1
        have hk : k₁ = k₂ := Fin.succ_injective _ (congrArg (fun x => x.2.1) h1)
        have hi : i₁ = i₂ := congrArg (fun x => x.2.2.1) h1
        have hf : f₁ = f₂ := congrArg (fun x => x.2.2.2) h1
        subst hc; subst hk; subst hi; subst hf; rfl
      · exfalso
        have hA := congrArg (fun x => x.2.1.1) h01
        have hB := congrArg (fun x => x.2.1.1) h10
        rw [(htree_c t₁).2.2.1, (htree_c t₂).2.2.2] at hA
        rw [(htree_c t₁).2.2.2, (htree_c t₂).2.2.1] at hB
        omega
    | inr p₂ =>
      exfalso
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (have h1 := congrArg Prod.fst ha; have h2 := congrArg Prod.fst hb;
         rw [(htree_c t₁).1] at *; rw [(htree_c t₁).2.1] at *;
         simp [dEdgeEnd0, dEdgeEnd1] at h1 h2; rw [h1] at h2; simp at h2)
  | inr p₁ =>
    cases e₂ with
    | inl t₂ =>
      exfalso
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (have h1 := congrArg Prod.fst ha; have h2 := congrArg Prod.fst hb;
         rw [(htree_c t₂).1] at *; rw [(htree_c t₂).2.1] at *;
         simp [dEdgeEnd0, dEdgeEnd1] at h1 h2; rw [← h1] at h2; simp at h2)
    | inr p₂ =>
      rcases p₁ with ⟨a₁, s₁⟩; rcases p₂ with ⟨a₂, s₂⟩
      rcases h with ⟨ha, hb⟩ | ⟨ha, _⟩
      · dsimp only [dEdgeEnd0, dEdgeEnd1] at ha hb
        have ha_eq : a₁ = a₂ := (leafEquiv d ℓ).symm.injective
          (Prod.ext (congrArg (fun x => x.2.2.1) ha) (congrArg (fun x => x.2.2.2) ha))
        subst ha_eq
        have hb_eq : (⟨(a₁.1 + s₁.1) % numLeaves d ℓ, _⟩ : Fin (numLeaves d ℓ)) =
            ⟨(a₁.1 + s₂.1) % numLeaves d ℓ, _⟩ :=
          (leafEquiv d ℓ).symm.injective
            (Prod.ext (congrArg (fun x => x.2.2.1) hb) (congrArg (fun x => x.2.2.2) hb))
        have hmod : (a₁.1 + s₁.1) % numLeaves d ℓ = (a₁.1 + s₂.1) % numLeaves d ℓ :=
          congrArg Fin.val hb_eq
        have hs_eq : s₁ = s₂ := by
          apply Fin.ext
          have hs1 : s₁.1 < numLeaves d ℓ := lt_trans s₁.2 hM_gt
          have hs2 : s₂.1 < numLeaves d ℓ := lt_trans s₂.2 hM_gt
          by_cases h1 : a₁.1 + s₁.1 < numLeaves d ℓ <;> by_cases h2 : a₁.1 + s₂.1 < numLeaves d ℓ
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
        subst hs_eq; rfl
      · exfalso
        have := congrArg Prod.fst ha
        simp [dEdgeEnd0, dEdgeEnd1] at this

/-- Incident edges in `D(d, ℓ)` at vertex `z`. -/
noncomputable def incDEdges {d ℓ : ℕ} (hd : 3 ≤ d) (z : DNode d ℓ) : Finset (DEdge d ℓ) :=
  Finset.univ.filter (fun e => dEdgeEnd0 hd e = z ∨ dEdgeEnd1 hd e = z)

lemma mem_incDEdges_iff {d ℓ : ℕ} (hd : 3 ≤ d) (z : DNode d ℓ) (e : DEdge d ℓ) :
    e ∈ incDEdges hd z ↔ dEdgeEnd0 hd e = z ∨ dEdgeEnd1 hd e = z := by
  simp [incDEdges]

/-- Every valid vertex `z ∈ validNodes d ℓ` has exact degree `d` in `D(d, ℓ)`. -/
lemma card_incDEdges {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) {z : DNode d ℓ}
    (hz : z ∈ validNodes d ℓ) : (incDEdges hd z).card = d := by
  have hMpos : 0 < numLeaves d ℓ := by
    dsimp only [numLeaves]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hM_gt : d - 1 < numLeaves d ℓ := by
    dsimp only [numLeaves]
    have hpow : 0 < (d - 1) ^ (ℓ - 1) := pow_pos (by omega) _
    have hge : d ≤ d * (d - 1) ^ (ℓ - 1) := Nat.le_mul_of_pos_right d hpow
    omega
  have hval := (Finset.mem_filter.mp hz).2
  rcases z with ⟨c, k, i₀, f₀⟩
  by_cases hk0 : k.1 = 0
  · -- Root of tree `c`: `d` edges `Sum.inl ⟨(c, 0, i, zeroSteps), _⟩`!
    obtain ⟨hi0, hf0⟩ := hval.1 hk0
    have hz_eq : (c, k, i₀, f₀) = treeRoot hd c := by
      refine Prod.ext rfl (Prod.ext (Fin.ext hk0) (Prod.ext (Fin.ext hi0) (funext fun t => Fin.ext (hf0 t))))
    rw [hz_eq]
    let mkRootE (i : Fin d) : DEdge d ℓ :=
      Sum.inl ⟨(c, ⟨0, by omega⟩, i, zeroSteps hd), fun _ _ => rfl⟩
    have hbij : incDEdges hd (treeRoot hd c) = (Finset.univ : Finset (Fin d)).image mkRootE := by
      ext e
      simp only [mem_incDEdges_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        cases e with
        | inl t =>
          rcases t with ⟨⟨c', k', i', f'⟩, hf'⟩
          rcases h with h0 | h1
          · dsimp only [dEdgeEnd0] at h0
            split_ifs at h0 with hk'0
            · have hc' : c' = c := congrArg Prod.fst h0
              subst hc'
              have h0lt : 0 < ℓ := by omega
              have hk'eq : k' = ⟨0, h0lt⟩ := Fin.ext hk'0
              subst hk'eq
              have hf'eq : f' = zeroSteps hd := funext fun t => Fin.ext (hf' t (Nat.zero_le _))
              subst hf'eq
              exact ⟨i', rfl⟩
            · exfalso; have := congrArg (fun x : DNode d ℓ => x.2.1.1) h0; simp [treeRoot] at this; omega
          · exfalso; have := congrArg (fun x : DNode d ℓ => x.2.1.1) h1; simp [dEdgeEnd1, treeRoot] at this
        | inr p =>
          exfalso
          rcases h with h0 | h1
          · have := congrArg (fun x : DNode d ℓ => x.2.1.1) h0; simp [dEdgeEnd0, treeRoot] at this; omega
          · have := congrArg (fun x : DNode d ℓ => x.2.1.1) h1; simp [dEdgeEnd1, treeRoot] at this; omega
      · rintro ⟨i, rfl⟩; left; simp [dEdgeEnd0, mkRootE]
    rw [hbij, Finset.card_image_of_injective _ (fun i₁ i₂ heq =>
      congrArg (fun t : TreeEdge d ℓ => t.1.2.2.1) (Sum.inl.inj heq))]
    simp
  · -- `k.1 = m + 1`!
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hf0_zero : ∀ t : Fin (ℓ - 1), m ≤ t.1 → (f₀ t).1 = 0 := fun t ht =>
      hval.2 (by dsimp only; omega) t (by dsimp only; omega)
    let kPar : Fin ℓ := ⟨m, by omega⟩
    let ePar : DEdge d ℓ := Sum.inl ⟨(c, kPar, i₀, f₀), fun t ht => hf0_zero t ht⟩
    by_cases hml : m + 1 < ℓ
    · -- Internal node (`1 ≤ m + 1 < ℓ`): `ePar` + `d - 1` child edges!
      let kCh : Fin ℓ := ⟨m + 1, hml⟩
      let eCh (j : Fin (d - 1)) : DEdge d ℓ :=
        Sum.inl ⟨(c, kCh, i₀, fun t => if t.1 = m then j else f₀ t), fun t ht => by
          have hne : t.1 ≠ m := by simp [kCh] at ht; omega
          simp only [hne, ↓reduceIte]
          exact hf0_zero t (by simp [kCh] at ht; omega)⟩
      have hbij : incDEdges hd (c, k, i₀, f₀) =
          insert ePar ((Finset.univ : Finset (Fin (d - 1))).image eCh) := by
        ext e
        simp only [mem_incDEdges_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro h
          cases e with
          | inl t =>
            rcases t with ⟨⟨c', k', i', f'⟩, hf'⟩
            rcases h with h0 | h1
            · right
              dsimp only [dEdgeEnd0] at h0
              split_ifs at h0 with hk'0
              · exfalso; have := congrArg (fun x => x.2.1.1) h0; simp [treeRoot] at this; omega
              · have hc' : c' = c := congrArg Prod.fst h0
                have hk' : k' = kCh := Fin.ext (by have := congrArg (fun x => x.2.1.1) h0; simp [kCh] at this ⊢; omega)
                have hi' : i' = i₀ := congrArg (fun x => x.2.2.1) h0
                have hfeq := congrArg (fun x => x.2.2.2) h0
                subst hc'; subst hk'; subst hi'
                refine ⟨f' ⟨m, by omega⟩, ?_⟩
                refine congrArg Sum.inl (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun t => ?_)))))
                by_cases htm : t.1 = m
                · simp only [htm, ↓reduceIte]
                  congr 1; exact Fin.ext htm.symm
                · simp only [htm, ↓reduceIte]
                  by_cases hlt : t.1 < m
                  · have hlt' : t.1 + 1 < kCh.1 := by simp [kCh]; omega
                    have := congrFun hfeq t
                    simpa [hlt'] using this.symm
                  · have hge : kCh.1 ≤ t.1 := by simp [kCh]; omega
                    have h1' := hf' t hge
                    have h2' := hf0_zero t (by omega)
                    dsimp only at h1'
                    exact Fin.ext (by omega)
            · left
              dsimp only [dEdgeEnd1] at h1
              have hc' : c' = c := congrArg Prod.fst h1
              have hk' : k' = kPar := Fin.ext (by have := congrArg (fun x : DNode d ℓ => x.2.1.1) h1; simp [kPar] at this ⊢; omega)
              have hi' : i' = i₀ := congrArg (fun x => x.2.2.1) h1
              have hf'eq : f' = f₀ := congrArg (fun x => x.2.2.2) h1
              subst hc'; subst hk'; subst hi'; subst hf'eq; rfl
          | inr p =>
            exfalso
            rcases h with h0 | h1
            · have := congrArg (fun x : DNode d ℓ => x.2.1.1) h0; simp [dEdgeEnd0] at this; omega
            · have := congrArg (fun x : DNode d ℓ => x.2.1.1) h1; simp [dEdgeEnd1] at this; omega
        · rintro (rfl | ⟨j, rfl⟩)
          · right; dsimp only [dEdgeEnd1, ePar]; exact Prod.ext rfl (Prod.ext (Fin.ext (by simp [kPar, hm])) rfl)
          · left
            dsimp only [dEdgeEnd0, eCh]
            have hne0 : kCh.1 ≠ 0 := by simp [kCh]
            simp only [hne0, ↓reduceIte]
            refine Prod.ext rfl (Prod.ext (Fin.ext (by simp [kCh, hm])) (Prod.ext rfl (funext fun t => ?_)))
            by_cases hlt : t.1 + 1 < kCh.1
            · have hne : t.1 ≠ m := by simp [kCh] at hlt; omega
              simp [hlt, hne]
            · simp only [hlt, ↓reduceIte]
              exact (Fin.ext (hf0_zero t (by simp [kCh] at hlt; omega))).symm
      rw [hbij, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
      · simp; omega
      · intro j₁ j₂ heq
        have hf := congrArg (fun t : TreeEdge d ℓ => t.1.2.2.2 ⟨m, by omega⟩) (Sum.inl.inj heq)
        simpa [eCh] using hf
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, _, heq⟩
        have hk := congrArg (fun t : TreeEdge d ℓ => t.1.2.1.1) (Sum.inl.inj heq)
        simp [kCh, kPar] at hk
    · -- Leaf node (`m + 1 = ℓ`): `ePar` + `d - 1` cross edges!
      have hm_eq : m + 1 = ℓ := by omega
      have hk_last : k = Fin.last ℓ := Fin.ext (by simp; omega)
      let a₀ : Fin (numLeaves d ℓ) := leafEquiv d ℓ (i₀, f₀)
      let eCr (s : Fin (d - 1)) : DEdge d ℓ :=
        if c = 0 then Sum.inr (a₀, s)
        else Sum.inr (⟨(a₀.1 + numLeaves d ℓ - s.1) % numLeaves d ℓ, Nat.mod_lt _ hMpos⟩, s)
      have hbij : incDEdges hd (c, k, i₀, f₀) =
          insert ePar ((Finset.univ : Finset (Fin (d - 1))).image eCr) := by
        ext e
        simp only [mem_incDEdges_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro h
          cases e with
          | inl t =>
            rcases t with ⟨⟨c', k', i', f'⟩, hf'⟩
            rcases h with h0 | h1
            · exfalso
              dsimp only [dEdgeEnd0] at h0
              split_ifs at h0 with hk'0
              · have := congrArg (fun x => x.2.1.1) h0; simp [treeRoot] at this; omega
              · have := congrArg (fun x => x.2.1.1) h0; simp at this; have := k'.2; omega
            · left
              dsimp only [dEdgeEnd1] at h1
              have hc' : c' = c := congrArg Prod.fst h1
              have hk' : k' = kPar := Fin.ext (by have := congrArg (fun x => x.2.1.1) h1; simp [kPar] at this ⊢; omega)
              have hi' : i' = i₀ := congrArg (fun x => x.2.2.1) h1
              have hf'eq : f' = f₀ := congrArg (fun x => x.2.2.2) h1
              subst hc'; subst hk'; subst hi'; subst hf'eq; rfl
          | inr p =>
            rcases p with ⟨a, s⟩
            right; refine ⟨s, ?_⟩
            rcases h with h0 | h1
            · dsimp only [dEdgeEnd0] at h0
              have hc0 : c = 0 := (congrArg Prod.fst h0).symm
              have ha0 : a = a₀ := by
                dsimp only [a₀]
                rw [← Equiv.apply_symm_apply (leafEquiv d ℓ) a]
                congr 1; exact Prod.ext (congrArg (fun x => x.2.2.1) h0) (congrArg (fun x => x.2.2.2) h0)
              subst ha0; simp [eCr, hc0]
            · dsimp only [dEdgeEnd1] at h1
              have hc1 : c = 1 := (congrArg Prod.fst h1).symm
              have hcne : c ≠ 0 := by rw [hc1]; decide
              have hb0 : (⟨(a.1 + s.1) % numLeaves d ℓ, Nat.mod_lt _ hMpos⟩ : Fin (numLeaves d ℓ)) = a₀ := by
                dsimp only [a₀]
                have := Prod.ext (congrArg (fun x => x.2.2.1) h1) (congrArg (fun x => x.2.2.2) h1)
                exact (leafEquiv d ℓ).symm.injective (by simpa [Equiv.symm_apply_apply] using this)
              simp only [eCr, hcne, ↓reduceIte]
              congr 1; refine Prod.ext (Fin.ext ?_) rfl
              dsimp only
              have hmod : (a.1 + s.1) % numLeaves d ℓ = a₀.1 := congrArg Fin.val hb0
              have hs_lt : s.1 < numLeaves d ℓ := lt_trans s.2 hM_gt
              have ha_lt : a.1 < numLeaves d ℓ := a.2
              by_cases hlt : a.1 + s.1 < numLeaves d ℓ
              · rw [Nat.mod_eq_of_lt hlt] at hmod
                have heq1 : a₀.1 + numLeaves d ℓ - s.1 = a.1 + numLeaves d ℓ := by omega
                rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
                have heq1 : a₀.1 + numLeaves d ℓ - s.1 = a.1 := by omega
                rw [heq1, Nat.mod_eq_of_lt ha_lt]
        · rintro (rfl | ⟨s, rfl⟩)
          · right; dsimp only [dEdgeEnd1, ePar]; exact Prod.ext rfl (Prod.ext (Fin.ext (by simp [kPar, hm])) rfl)
          · by_cases hc0 : c = 0
            · left; simp only [eCr, hc0, ↓reduceIte, dEdgeEnd0, a₀, Equiv.symm_apply_apply]
              exact Prod.ext rfl (Prod.ext hk_last.symm rfl)
            · right; simp only [eCr, hc0, ↓reduceIte, dEdgeEnd1]
              have hc1 : (1 : Fin 2) = c := by fin_cases c <;> simp_all
              have hback : (⟨((a₀.1 + numLeaves d ℓ - s.1) % numLeaves d ℓ + s.1) % numLeaves d ℓ,
                  Nat.mod_lt _ hMpos⟩ : Fin (numLeaves d ℓ)) = a₀ := by
                apply Fin.ext
                dsimp only
                have hs_lt : s.1 < numLeaves d ℓ := lt_trans s.2 hM_gt
                have ha0_lt : a₀.1 < numLeaves d ℓ := a₀.2
                rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt ha0_lt]
              rw [hback]
              dsimp only [a₀]; rw [Equiv.symm_apply_apply]
              exact Prod.ext hc1 (Prod.ext hk_last.symm rfl)
      rw [hbij, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
      · simp; omega
      · intro s₁ s₂ heq
        by_cases hc0 : c = 0 <;> simp only [eCr, hc0, ↓reduceIte] at heq <;>
          exact congrArg Prod.snd (Sum.inr.inj heq)
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
        by_cases hc0 : c = 0 <;> simp [eCr, ePar, hc0] at heq

/-- The `d` root-leaf edge-vertices `R_0` (edges incident to `treeRoot 0`). -/
noncomputable def starLeafVerts (q ℓ : ℕ) (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) : Finset (StarVert q ℓ) :=
  (Finset.univ : Finset (Fin (q - 1))).image
    (fun i => Sum.inr (Sum.inl ⟨(0, ⟨0, by omega⟩, i, zeroSteps (by omega)), fun _ _ => rfl⟩))

/-- The root set `R = {x, x'} ∪ R_0` of the star transformer. -/
noncomputable def starRoots (q ℓ : ℕ) (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) : Finset (StarVert q ℓ) :=
  {Sum.inl 0, Sum.inl 1} ∪ starLeafVerts q ℓ hq hℓ

/-- The `q`-clique in `StarVert q ℓ` for node `z` and star center `c`. -/
noncomputable def nodeClique {q ℓ : ℕ} (hq : 4 ≤ q) (c : Fin 2) (z : DNode (q - 1) ℓ) :
    Finset (StarVert q ℓ) :=
  insert (Sum.inl c) ((incDEdges (by omega) z).image Sum.inr)

/-- The two `K_q`-decompositions (`b = 0` covers `star(1)`, `b = 1` covers `star(0)`). -/
noncomputable def starDecomp (q ℓ : ℕ) (hq : 4 ≤ q) (b : Fin 2) :
    Finset (Finset (StarVert q ℓ)) :=
  ((validNodes (q - 1) ℓ).erase (treeRoot (by omega) 0)).image
    (fun z => nodeClique hq (dNodeColor z + b) z)

/-- The star edges at center `c : Fin 2` to the `d` root-leaves `R_0`. -/
noncomputable def centerStarEdges (q ℓ : ℕ) (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) (c : Fin 2) :
    Finset (Finset (StarVert q ℓ)) :=
  (starLeafVerts q ℓ hq hℓ).image (fun v => ({Sum.inl c, v} : Finset (StarVert q ℓ)))

/-- The edge set `E_T` of the depth-`ℓ` star transformer. -/
noncomputable def starEdges (q ℓ : ℕ) (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) :
    Finset (Finset (StarVert q ℓ)) :=
  ((starDecomp q ℓ hq 0).biUnion cliqueEdges) \ centerStarEdges q ℓ hq hℓ 1

private lemma mem_starLeafVerts_iff {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) (e : DEdge (q - 1) ℓ) :
    (Sum.inr e : StarVert q ℓ) ∈ starLeafVerts q ℓ hq hℓ ↔
      e ∈ incDEdges (by omega) (treeRoot (by omega) 0) := by
  have hd : 3 ≤ q - 1 := by omega
  simp only [starLeafVerts, Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq,
    mem_incDEdges_iff]
  constructor
  · rintro ⟨i, rfl⟩; left; simp [dEdgeEnd0]
  · intro h
    cases e with
    | inl t =>
      rcases t with ⟨⟨c, k, i, f⟩, hf⟩
      rcases h with h0 | h1
      · dsimp only [dEdgeEnd0] at h0
        split_ifs at h0 with hk0
        · have hc : c = 0 := congrArg Prod.fst h0
          subst hc
          have h0lt : 0 < ℓ := by omega
          have hkeq : k = ⟨0, h0lt⟩ := Fin.ext hk0
          subst hkeq
          have hfeq : f = zeroSteps hd := funext fun t => Fin.ext (hf t (Nat.zero_le _))
          subst hfeq
          exact ⟨i, rfl⟩
        · exfalso; have := congrArg (fun x : DNode (q - 1) ℓ => x.2.1.1) h0; simp [treeRoot] at this; omega
      · exfalso; have := congrArg (fun x : DNode (q - 1) ℓ => x.2.1.1) h1; simp [dEdgeEnd1, treeRoot] at this
    | inr p =>
      exfalso
      rcases h with h0 | h1
      · have := congrArg (fun x : DNode (q - 1) ℓ => x.2.1.1) h0; simp [dEdgeEnd0, treeRoot] at this; omega
      · have := congrArg (fun x : DNode (q - 1) ℓ => x.2.1.1) h1; simp [dEdgeEnd1, treeRoot] at this; omega

/-- Complete verification of the depth-`ℓ` star transformer: simplicity, root independence,
both `K_q`-decompositions, and `HasRooted2Density ≤ (2q(ℓ - 1) + 1) / (2(ℓ - 1))`. -/
theorem star_transformer_properties {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) :
    IsSimpleEdgeSet (starEdges q ℓ hq hℓ) ∧
    (∀ e ∈ starEdges q ℓ hq hℓ, ¬ (e ⊆ starRoots q ℓ hq hℓ)) ∧
    Disjoint (starEdges q ℓ hq hℓ) (centerStarEdges q ℓ hq hℓ 0) ∧
    Disjoint (starEdges q ℓ hq hℓ) (centerStarEdges q ℓ hq hℓ 1) ∧
    IsKqDecomp q (starEdges q ℓ hq hℓ ∪ centerStarEdges q ℓ hq hℓ 1) (starDecomp q ℓ hq 0) ∧
    IsKqDecomp q (starEdges q ℓ hq hℓ ∪ centerStarEdges q ℓ hq hℓ 0) (starDecomp q ℓ hq 1) ∧
    HasRooted2Density (starEdges q ℓ hq hℓ) (starRoots q ℓ hq hℓ)
      (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
  have hd : 3 ≤ q - 1 := by omega
  have hDecomp_gen : ∀ b : Fin 2,
      IsKqDecomp q ((starDecomp q ℓ hq b).biUnion cliqueEdges) (starDecomp q ℓ hq b) := by
    intro b
    refine ⟨?_, rfl, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨z, hz, rfl⟩
      dsimp only [nodeClique]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ Sum.inr_injective,
        card_incDEdges hd hℓ (Finset.mem_erase.mp hz).2]
      omega
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp hQ₁ with ⟨z₁, _, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨z₂, _, rfl⟩
      have hz_ne : z₁ ≠ z₂ := fun h => hne (h ▸ rfl)
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp he1).2
      have hx1 : x ∈ nodeClique hq (dNodeColor z₁ + b) z₁ := (mem_cliqueEdges_iff.mp he1).1 (by simp)
      have hy1 : y ∈ nodeClique hq (dNodeColor z₁ + b) z₁ := (mem_cliqueEdges_iff.mp he1).1 (by simp)
      have hx2 : x ∈ nodeClique hq (dNodeColor z₂ + b) z₂ := (mem_cliqueEdges_iff.mp he2).1 (by simp)
      have hy2 : y ∈ nodeClique hq (dNodeColor z₂ + b) z₂ := (mem_cliqueEdges_iff.mp he2).1 (by simp)
      cases x with
      | inl c₁ =>
        cases y with
        | inl c₂ =>
          simp only [nodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, Sum.inl.injEq] at hx1 hy1
          exact hxy (by rw [hx1, hy1])
        | inr e_d =>
          simp only [nodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right] at hx1 hy1 hx2 hy2
          have hopp : dNodeColor z₁ ≠ dNodeColor z₂ := by
            rcases (mem_incDEdges_iff hd z₁ e_d).mp hy1 with rfl | rfl <;>
            rcases (mem_incDEdges_iff hd z₂ e_d).mp hy2 with h2 | h2
            · exact absurd h2 hz_ne
            · rw [← h2]; exact dEdgeEnds_opp_color hd e_d
            · rw [← h2]; exact (dEdgeEnds_opp_color hd e_d).symm
            · exact absurd h2 hz_ne
          exact hopp (add_right_cancel (hx1.symm.trans hx2))
      | inr e_d1 =>
        cases y with
        | inl c₂ =>
          simp only [nodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right] at hx1 hy1 hx2 hy2
          have hopp : dNodeColor z₁ ≠ dNodeColor z₂ := by
            rcases (mem_incDEdges_iff hd z₁ e_d1).mp hx1 with rfl | rfl <;>
            rcases (mem_incDEdges_iff hd z₂ e_d1).mp hx2 with h2 | h2
            · exact absurd h2 hz_ne
            · rw [← h2]; exact dEdgeEnds_opp_color hd e_d1
            · rw [← h2]; exact (dEdgeEnds_opp_color hd e_d1).symm
            · exact absurd h2 hz_ne
          exact hopp (add_right_cancel (hy1.symm.trans hy2))
        | inr e_d2 =>
          simp only [nodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or,
            Sum.inr.injEq, exists_eq_right] at hx1 hy1 hx2 hy2
          have heq1 : ({dEdgeEnd0 hd e_d1, dEdgeEnd1 hd e_d1} : Finset (DNode (q - 1) ℓ)) = {z₁, z₂} := by
            rcases (mem_incDEdges_iff hd z₁ e_d1).mp hx1 with h1 | h1 <;>
            rcases (mem_incDEdges_iff hd z₂ e_d1).mp hx2 with h2 | h2
            · exact absurd (h1.symm.trans h2) hz_ne
            · rw [h1, h2]
            · rw [h1, h2, Finset.pair_comm]
            · exact absurd (h1.symm.trans h2) hz_ne
          have heq2 : ({dEdgeEnd0 hd e_d2, dEdgeEnd1 hd e_d2} : Finset (DNode (q - 1) ℓ)) = {z₁, z₂} := by
            rcases (mem_incDEdges_iff hd z₁ e_d2).mp hy1 with h1 | h1 <;>
            rcases (mem_incDEdges_iff hd z₂ e_d2).mp hy2 with h2 | h2
            · exact absurd (h1.symm.trans h2) hz_ne
            · rw [h1, h2]
            · rw [h1, h2, Finset.pair_comm]
            · exact absurd (h1.symm.trans h2) hz_ne
          exact hxy (congrArg Sum.inr (dEdges_simple hd hℓ (heq1.trans heq2.symm)))
  have hbiUnion_mem : ∀ (b : Fin 2) (f : Finset (StarVert q ℓ)),
      f ∈ (starDecomp q ℓ hq b).biUnion cliqueEdges ↔
      (∃ e₁ e₂ : DEdge (q - 1) ℓ, e₁ ≠ e₂ ∧ f = {Sum.inr e₁, Sum.inr e₂} ∧
        ∃ z ∈ (validNodes (q - 1) ℓ).erase (treeRoot hd 0), e₁ ∈ incDEdges hd z ∧ e₂ ∈ incDEdges hd z) ∨
      (∃ (c : Fin 2) (e : DEdge (q - 1) ℓ), f = {Sum.inl c, Sum.inr e} ∧
        (Sum.inr e : StarVert q ℓ) ∉ starLeafVerts q ℓ hq hℓ) ∨
      f ∈ centerStarEdges q ℓ hq hℓ (1 + b) := by
    intro b f
    have hroot_color : dNodeColor (treeRoot (d := q - 1) (ℓ := ℓ) hd 0) = 0 := rfl
    constructor
    · intro hf
      rcases Finset.mem_biUnion.mp hf with ⟨Q, hQ, hfQ⟩
      rcases Finset.mem_image.mp hQ with ⟨z, hz, rfl⟩
      have hzne : z ≠ treeRoot hd 0 := (Finset.mem_erase.mp hz).1
      obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp hfQ).2
      have hx := (mem_cliqueEdges_iff.mp hfQ).1 (by simp : x ∈ ({x, y} : Finset _))
      have hy := (mem_cliqueEdges_iff.mp hfQ).1 (by simp : y ∈ ({x, y} : Finset _))
      cases x with
      | inl c₁ =>
        cases y with
        | inl c₂ =>
          simp only [nodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, Sum.inl.injEq] at hx hy
          exact absurd (by rw [hx, hy]) hxy
        | inr e =>
          simp only [nodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right] at hx hy
          by_cases heL : (Sum.inr e : StarVert q ℓ) ∈ starLeafVerts q ℓ hq hℓ
          · right; right
            have hincR := (mem_starLeafVerts_iff hq hℓ e).mp heL
            have hcol_z : dNodeColor z = 1 := by
              have hne_col : dNodeColor z ≠ dNodeColor (treeRoot (d := q - 1) (ℓ := ℓ) hd 0) := by
                rcases (mem_incDEdges_iff hd z e).mp hy with hz0 | hz1 <;>
                rcases (mem_incDEdges_iff hd (treeRoot hd 0) e).mp hincR with hr0 | hr1
                · exact absurd (hz0.symm.trans hr0) hzne
                · rw [← hz0, ← hr1]; exact dEdgeEnds_opp_color hd e
                · rw [← hz1, ← hr0]; exact (dEdgeEnds_opp_color hd e).symm
                · exact absurd (hz1.symm.trans hr1) hzne
              rw [hroot_color] at hne_col
              generalize dNodeColor z = cz at hne_col; fin_cases cz <;> simp_all
            rw [hx, hcol_z]
            exact Finset.mem_image.mpr ⟨Sum.inr e, heL, rfl⟩
          · right; left; exact ⟨c₁, e, rfl, heL⟩
      | inr e₁ =>
        cases y with
        | inl c₂ =>
          simp only [nodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right] at hx hy
          rw [Finset.pair_comm]
          by_cases heL : (Sum.inr e₁ : StarVert q ℓ) ∈ starLeafVerts q ℓ hq hℓ
          · right; right
            have hincR := (mem_starLeafVerts_iff hq hℓ e₁).mp heL
            have hcol_z : dNodeColor z = 1 := by
              have hne_col : dNodeColor z ≠ dNodeColor (treeRoot (d := q - 1) (ℓ := ℓ) hd 0) := by
                rcases (mem_incDEdges_iff hd z e₁).mp hx with hz0 | hz1 <;>
                rcases (mem_incDEdges_iff hd (treeRoot hd 0) e₁).mp hincR with hr0 | hr1
                · exact absurd (hz0.symm.trans hr0) hzne
                · rw [← hz0, ← hr1]; exact dEdgeEnds_opp_color hd e₁
                · rw [← hz1, ← hr0]; exact (dEdgeEnds_opp_color hd e₁).symm
                · exact absurd (hz1.symm.trans hr1) hzne
              rw [hroot_color] at hne_col
              generalize dNodeColor z = cz at hne_col; fin_cases cz <;> simp_all
            rw [hy, hcol_z]
            exact Finset.mem_image.mpr ⟨Sum.inr e₁, heL, rfl⟩
          · right; left; exact ⟨c₂, e₁, rfl, heL⟩
        | inr e₂ =>
          simp only [nodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or,
            Sum.inr.injEq, exists_eq_right] at hx hy
          left; exact ⟨e₁, e₂, fun h => hxy (congrArg Sum.inr h), rfl, z, hz, hx, hy⟩
    · rintro (⟨e₁, e₂, hne, rfl, z, hz, h1, h2⟩ | ⟨c, e, rfl, hnotL⟩ | hstar)
      · refine Finset.mem_biUnion.mpr ⟨nodeClique hq (dNodeColor z + b) z,
          Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
        exact pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h1),
           Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h2),
           fun h => hne (Sum.inr.inj h)⟩
      · have hnotR : e ∉ incDEdges hd (treeRoot hd 0) := fun h => hnotL ((mem_starLeafVerts_iff hq hℓ e).mpr h)
        have hne0 : dEdgeEnd0 hd e ≠ treeRoot hd 0 := fun h => hnotR ((mem_incDEdges_iff hd _ e).mpr (Or.inl h))
        have hne1 : dEdgeEnd1 hd e ≠ treeRoot hd 0 := fun h => hnotR ((mem_incDEdges_iff hd _ e).mpr (Or.inr h))
        have hval := dEdgeEnds_valid hd hℓ e
        have hopp := dEdgeEnds_opp_color hd e
        have hex : ∃ z ∈ (validNodes (q - 1) ℓ).erase (treeRoot hd 0), e ∈ incDEdges hd z ∧ dNodeColor z + b = c := by
          by_cases hc0 : dNodeColor (dEdgeEnd0 hd e) + b = c
          · exact ⟨dEdgeEnd0 hd e, Finset.mem_erase.mpr ⟨hne0, hval.1⟩,
              (mem_incDEdges_iff hd _ e).mpr (Or.inl rfl), hc0⟩
          · refine ⟨dEdgeEnd1 hd e, Finset.mem_erase.mpr ⟨hne1, hval.2⟩,
              (mem_incDEdges_iff hd _ e).mpr (Or.inr rfl), ?_⟩
            generalize dNodeColor (dEdgeEnd0 hd e) = c0 at hopp hc0
            generalize dNodeColor (dEdgeEnd1 hd e) = c1 at hopp
            fin_cases c0 <;> fin_cases c1 <;> fin_cases b <;> fin_cases c <;> simp_all
        obtain ⟨z, hz, hinc, hcol⟩ := hex
        refine Finset.mem_biUnion.mpr ⟨nodeClique hq (dNodeColor z + b) z,
          Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
        rw [hcol]
        exact pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hinc), by simp⟩
      · rcases Finset.mem_image.mp hstar with ⟨v, hvL, rfl⟩
        rcases Finset.mem_image.mp hvL with ⟨i, _, rfl⟩
        let e : DEdge (q - 1) ℓ := Sum.inl ⟨(0, ⟨0, by omega⟩, i, zeroSteps hd), fun _ _ => rfl⟩
        let z := dEdgeEnd1 hd e
        have hzne : z ≠ treeRoot hd 0 := by
          intro h; have := congrArg (fun x : DNode (q - 1) ℓ => x.2.1.1) h; simp [z, e, dEdgeEnd1, treeRoot] at this
        have hcol : dNodeColor z = 1 := rfl
        refine Finset.mem_biUnion.mpr ⟨nodeClique hq (dNodeColor z + b) z,
          Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzne, (dEdgeEnds_valid hd hℓ e).2⟩, rfl⟩, ?_⟩
        rw [hcol]
        exact pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_insert_self _ _,
           Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((mem_incDEdges_iff hd z e).mpr (Or.inr rfl))),
           by simp⟩
  have hstarEdges_iff : ∀ f, f ∈ starEdges q ℓ hq hℓ ↔
      (∃ e₁ e₂ : DEdge (q - 1) ℓ, e₁ ≠ e₂ ∧ f = {Sum.inr e₁, Sum.inr e₂} ∧
        ∃ z ∈ (validNodes (q - 1) ℓ).erase (treeRoot hd 0), e₁ ∈ incDEdges hd z ∧ e₂ ∈ incDEdges hd z) ∨
      (∃ (c : Fin 2) (e : DEdge (q - 1) ℓ), f = {Sum.inl c, Sum.inr e} ∧
        (Sum.inr e : StarVert q ℓ) ∉ starLeafVerts q ℓ hq hℓ) := by
    intro f
    simp only [starEdges, Finset.mem_sdiff, hbiUnion_mem 0 f, add_zero]
    constructor
    · rintro ⟨h1 | h2 | h3, hnot⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd h3 hnot
    · intro h
      refine ⟨h.elim Or.inl (Or.inr ∘ Or.inl), fun hstar => ?_⟩
      rcases Finset.mem_image.mp hstar with ⟨v, hvL, rfl⟩
      rcases Finset.mem_image.mp hvL with ⟨i, _, rfl⟩
      rcases h with ⟨_, _, _, heq, _⟩ | ⟨_, _, heq, hnotL⟩
      · rw [pair_eq_pair_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      · rw [pair_eq_pair_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hnotL (h ▸ hvL)
        · simp at h
  have hSim : IsSimpleEdgeSet (starEdges q ℓ hq hℓ) := fun f hf =>
    isSimpleEdgeSet_of_decomp (hDecomp_gen 0) f (Finset.mem_sdiff.mp hf).1
  have hInd : ∀ f ∈ starEdges q ℓ hq hℓ, ¬ (f ⊆ starRoots q ℓ hq hℓ) := by
    intro f hf hsub
    rcases (hstarEdges_iff f).mp hf with ⟨e₁, e₂, hne, rfl, z, hz, h1, h2⟩ | ⟨c, e, rfl, hnotL⟩
    · have hzne : z ≠ treeRoot hd 0 := (Finset.mem_erase.mp hz).1
      have h1L : (Sum.inr e₁ : StarVert q ℓ) ∈ starLeafVerts q ℓ hq hℓ := by
        rcases Finset.mem_union.mp (hsub (by simp : (Sum.inr e₁ : StarVert q ℓ) ∈ _)) with h | h
        · simp at h
        · exact h
      have h2L : (Sum.inr e₂ : StarVert q ℓ) ∈ starLeafVerts q ℓ hq hℓ := by
        rcases Finset.mem_union.mp (hsub (by simp : (Sum.inr e₂ : StarVert q ℓ) ∈ _)) with h | h
        · simp at h
        · exact h
      have hr1 := (mem_starLeafVerts_iff hq hℓ e₁).mp h1L
      have hr2 := (mem_starLeafVerts_iff hq hℓ e₂).mp h2L
      have heq1 : ({dEdgeEnd0 hd e₁, dEdgeEnd1 hd e₁} : Finset (DNode (q - 1) ℓ)) = {treeRoot hd 0, z} := by
        rcases (mem_incDEdges_iff hd _ e₁).mp hr1 with a | a <;>
        rcases (mem_incDEdges_iff hd _ e₁).mp h1 with b | b
        · exact absurd (b.symm.trans a) hzne
        · rw [a, b]
        · rw [a, b, Finset.pair_comm]
        · exact absurd (b.symm.trans a) hzne
      have heq2 : ({dEdgeEnd0 hd e₂, dEdgeEnd1 hd e₂} : Finset (DNode (q - 1) ℓ)) = {treeRoot hd 0, z} := by
        rcases (mem_incDEdges_iff hd _ e₂).mp hr2 with a | a <;>
        rcases (mem_incDEdges_iff hd _ e₂).mp h2 with b | b
        · exact absurd (b.symm.trans a) hzne
        · rw [a, b]
        · rw [a, b, Finset.pair_comm]
        · exact absurd (b.symm.trans a) hzne
      exact hne (dEdges_simple hd hℓ (heq1.trans heq2.symm))
    · rcases Finset.mem_union.mp (hsub (by simp : (Sum.inr e : StarVert q ℓ) ∈ _)) with h | h
      · simp at h
      · exact hnotL h
  have hDisj1 : Disjoint (starEdges q ℓ hq hℓ) (centerStarEdges q ℓ hq hℓ 1) := Finset.sdiff_disjoint
  have hDisj0 : Disjoint (starEdges q ℓ hq hℓ) (centerStarEdges q ℓ hq hℓ 0) := by
    rw [Finset.disjoint_left]; intro f hf h0
    rcases Finset.mem_image.mp h0 with ⟨v, hvL, rfl⟩
    exact hInd _ hf fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_right _ hvL
  have hEq0 : (starDecomp q ℓ hq 0).biUnion cliqueEdges = starEdges q ℓ hq hℓ ∪ centerStarEdges q ℓ hq hℓ 1 := by
    ext f; simp only [Finset.mem_union, hbiUnion_mem 0 f, hstarEdges_iff f, add_zero]; exact or_assoc.symm
  have hEq1 : (starDecomp q ℓ hq 1).biUnion cliqueEdges = starEdges q ℓ hq hℓ ∪ centerStarEdges q ℓ hq hℓ 0 := by
    ext f
    have h11 : (1 : Fin 2) + 1 = 0 := by decide
    simp only [Finset.mem_union, hbiUnion_mem 1 f, hstarEdges_iff f, h11]; exact or_assoc.symm
  have hB0 : IsKqDecomp q (starEdges q ℓ hq hℓ ∪ centerStarEdges q ℓ hq hℓ 1) (starDecomp q ℓ hq 0) := by
    have h := hDecomp_gen 0; rwa [hEq0] at h
  have hB1 : IsKqDecomp q (starEdges q ℓ hq hℓ ∪ centerStarEdges q ℓ hq hℓ 0) (starDecomp q ℓ hq 1) := by
    have h := hDecomp_gen 1; rwa [hEq1] at h
  -- Line-graph degree of every nonroot `Sum.inr e` is `2 * (q - 2)`:
  have hdeg_nonroot_line : ∀ e : DEdge (q - 1) ℓ,
      (Sum.inr e : StarVert q ℓ) ∉ starLeafVerts q ℓ hq hℓ →
      ((starEdges q ℓ hq hℓ).filter (fun f => Sum.inr e ∈ f ∧ ¬ (∃ c, Sum.inl c ∈ f))).card = 2 * (q - 2) := by
    intro e hnotL
    have hnotR : e ∉ incDEdges hd (treeRoot hd 0) := fun h => hnotL ((mem_starLeafVerts_iff hq hℓ e).mpr h)
    let z₀ := dEdgeEnd0 hd e
    let z₁ := dEdgeEnd1 hd e
    have hz0ne : z₀ ≠ treeRoot hd 0 := fun h => hnotR ((mem_incDEdges_iff hd _ e).mpr (Or.inl h))
    have hz1ne : z₁ ≠ treeRoot hd 0 := fun h => hnotR ((mem_incDEdges_iff hd _ e).mpr (Or.inr h))
    have hval := dEdgeEnds_valid hd hℓ e
    have hz01 : z₀ ≠ z₁ := fun h => dEdgeEnds_opp_color hd e (congrArg dNodeColor h)
    let nbrs := ((incDEdges hd z₀).erase e) ∪ ((incDEdges hd z₁).erase e)
    have hdisj_z : Disjoint ((incDEdges hd z₀).erase e) ((incDEdges hd z₁).erase e) := by
      rw [Finset.disjoint_left]; intro e' h0 h1
      rcases Finset.mem_erase.mp h0 with ⟨hne, h0'⟩
      rcases Finset.mem_erase.mp h1 with ⟨_, h1'⟩
      have heq_e : ({dEdgeEnd0 hd e, dEdgeEnd1 hd e} : Finset (DNode (q - 1) ℓ)) = {z₀, z₁} := rfl
      have heq_e' : ({dEdgeEnd0 hd e', dEdgeEnd1 hd e'} : Finset (DNode (q - 1) ℓ)) = {z₀, z₁} := by
        rcases (mem_incDEdges_iff hd _ e').mp h0' with a | a <;>
        rcases (mem_incDEdges_iff hd _ e').mp h1' with b | b
        · exact absurd (a.symm.trans b) hz01
        · rw [a, b]
        · rw [a, b, Finset.pair_comm]
        · exact absurd (a.symm.trans b) hz01
      exact hne (dEdges_simple hd hℓ (heq_e'.trans heq_e.symm))
    have hnbrs_card : nbrs.card = 2 * (q - 2) := by
      rw [Finset.card_union_of_disjoint hdisj_z,
        Finset.card_erase_of_mem ((mem_incDEdges_iff hd _ e).mpr (Or.inl rfl)),
        Finset.card_erase_of_mem ((mem_incDEdges_iff hd _ e).mpr (Or.inr rfl)),
        card_incDEdges hd hℓ hval.1, card_incDEdges hd hℓ hval.2]
      omega
    have hbij : nbrs.image (fun e' => ({Sum.inr e, Sum.inr e'} : Finset (StarVert q ℓ))) =
        (starEdges q ℓ hq hℓ).filter (fun f => Sum.inr e ∈ f ∧ ¬ (∃ c, Sum.inl c ∈ f)) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_filter, hstarEdges_iff f]
      constructor
      · rintro ⟨e', he', rfl⟩
        refine ⟨Or.inl ⟨e, e', ?_, rfl, ?_⟩, by simp, ?_⟩
        · rcases Finset.mem_union.mp he' with h | h <;> exact (Finset.mem_erase.mp h).1.symm
        · rcases Finset.mem_union.mp he' with h | h
          · exact ⟨z₀, Finset.mem_erase.mpr ⟨hz0ne, hval.1⟩,
              (mem_incDEdges_iff hd _ e).mpr (Or.inl rfl), (Finset.mem_erase.mp h).2⟩
          · exact ⟨z₁, Finset.mem_erase.mpr ⟨hz1ne, hval.2⟩,
              (mem_incDEdges_iff hd _ e).mpr (Or.inr rfl), (Finset.mem_erase.mp h).2⟩
        · rintro ⟨c, hc⟩; simp at hc
      · rintro ⟨(⟨e₁, e₂, hne, rfl, z, _, h1, h2⟩ | ⟨c, _, rfl, _⟩), hmem, hnoinl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hmem
          rcases hmem with rfl | rfl
          · refine ⟨e₂, ?_, rfl⟩
            rcases (mem_incDEdges_iff hd z e).mp h1 with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne.symm, h2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne.symm, h2⟩)
          · refine ⟨e₁, ?_, Finset.pair_comm _ _⟩
            rcases (mem_incDEdges_iff hd z e).mp h2 with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, h1⟩)
        · exfalso; exact hnoinl ⟨c, by simp⟩
    rw [← hbij, Finset.card_image_of_injOn]
    · exact hnbrs_card
    · intro a ha b hb heq
      rw [Finset.mem_coe] at ha hb
      have hne_a : a ≠ e := by rcases Finset.mem_union.mp ha with h | h <;> exact (Finset.mem_erase.mp h).1
      rw [pair_eq_pair_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Sum.inr.inj h2
      · exact absurd (Sum.inr.inj h2) hne_a
  -- Density bound `HasRooted2Density (starEdges q ℓ) (starRoots q ℓ) (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1))`:
  have hDens : HasRooted2Density (starEdges q ℓ hq hℓ) (starRoots q ℓ hq hℓ)
      (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
    let nonroots : Finset (StarVert q ℓ) := Finset.univ \ starRoots q ℓ hq hℓ
    let lineEdges : Finset (Finset (StarVert q ℓ)) :=
      (starEdges q ℓ hq hℓ).filter (fun f => ¬ (∃ c, Sum.inl c ∈ f))
    have hnonroot_iff : ∀ v : StarVert q ℓ, v ∈ nonroots ↔
        ∃ e : DEdge (q - 1) ℓ, v = Sum.inr e ∧ (Sum.inr e : StarVert q ℓ) ∉ starLeafVerts q ℓ hq hℓ := by
      intro v
      simp only [nonroots, starRoots, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      cases v with
      | inl c => fin_cases c <;> simp
      | inr e => simp
    have hrooted_S : ∀ S ⊆ nonroots,
        let H := (starEdges q ℓ hq hℓ).filter (fun f => f ⊆ S ∪ starRoots q ℓ hq hℓ)
        (2 * (ℓ - 1)) * H.card ≤ (2 * q * (ℓ - 1) + 1) * S.card := by
      intro S hS H
      let H_sp := H.filter (fun f => ∃ c, Sum.inl c ∈ f)
      let H_in := lineEdges.filter (fun f => f ⊆ S)
      let H_h := lineEdges.filter (fun f => (f ∩ S).card = 1 ∧ (f ∩ starLeafVerts q ℓ hq hℓ).card = 1)
      let H_t := lineEdges.filter (fun f => (f ∩ S).card = 1 ∧ (f ∩ (nonroots \ S)).card = 1)
      have hH_sp : H_sp.card ≤ 2 * S.card := by
        have hsub : H_sp ⊆ ((Finset.univ : Finset (Fin 2)) ×ˢ S).image
            (fun p => ({Sum.inl p.1, p.2} : Finset (StarVert q ℓ))) := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfH, c, hc⟩
          rcases Finset.mem_filter.mp hfH with ⟨hfE, hfSub⟩
          rcases (hstarEdges_iff f).mp hfE with ⟨_, _, _, rfl, _⟩ | ⟨c', e, rfl, hnotL⟩
          · simp at hc
          · have heS : (Sum.inr e : StarVert q ℓ) ∈ S := by
              rcases Finset.mem_union.mp (hfSub (by simp : (Sum.inr e : StarVert q ℓ) ∈ _)) with h | h
              · exact h
              · rcases Finset.mem_union.mp h with h' | h'
                · simp at h'
                · exact absurd h' hnotL
            exact Finset.mem_image.mpr ⟨(c', Sum.inr e), Finset.mem_product.mpr ⟨Finset.mem_univ _, heS⟩, rfl⟩
        calc H_sp.card ≤ (((Finset.univ : Finset (Fin 2)) ×ˢ S).image _).card := Finset.card_le_card hsub
          _ ≤ ((Finset.univ : Finset (Fin 2)) ×ˢ S).card := Finset.card_image_le
          _ = 2 * S.card := by simp [Finset.card_product]
      have hH_cov : H ⊆ H_sp ∪ H_in ∪ H_h := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfE, hfSub⟩
        by_cases hsp : ∃ c, Sum.inl c ∈ f
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hsp⟩))
        · have hfL : f ∈ lineEdges := Finset.mem_filter.mpr ⟨hfE, hsp⟩
          obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hSim f hfE)
          have haU := hfSub (by simp : a ∈ ({a, b} : Finset _))
          have hbU := hfSub (by simp : b ∈ ({a, b} : Finset _))
          have hdisjSR : Disjoint S (starRoots q ℓ hq hℓ) := Disjoint.mono_left hS Finset.sdiff_disjoint
          by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfL, fun x hx => ?_⟩))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · have hbR : b ∈ starRoots q ℓ hq hℓ := (Finset.mem_union.mp hbU).resolve_left hbS
            have hbL : b ∈ starLeafVerts q ℓ hq hℓ := by
              rcases Finset.mem_union.mp hbR with h | h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl
                · exact absurd ⟨0, by simp⟩ hsp
                · exact absurd ⟨1, by simp⟩ hsp
              · exact h
            have haNotL : a ∉ starLeafVerts q ℓ hq hℓ := fun h =>
              Finset.disjoint_left.mp hdisjSR haS (Finset.mem_union_right _ h)
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfL, ?_, ?_⟩)
            · have : ({a, b} : Finset _) ∩ S = {a} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor; · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hbS
                · rintro rfl; exact ⟨Or.inl rfl, haS⟩
              rw [this]; simp
            · have : ({a, b} : Finset _) ∩ starLeafVerts q ℓ hq hℓ = {b} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor; · rintro ⟨rfl | rfl, hx⟩; exact absurd hx haNotL; rfl
                · rintro rfl; exact ⟨Or.inr rfl, hbL⟩
              rw [this]; simp
          · have haR : a ∈ starRoots q ℓ hq hℓ := (Finset.mem_union.mp haU).resolve_left haS
            have haL : a ∈ starLeafVerts q ℓ hq hℓ := by
              rcases Finset.mem_union.mp haR with h | h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl
                · exact absurd ⟨0, by simp⟩ hsp
                · exact absurd ⟨1, by simp⟩ hsp
              · exact h
            have hbNotL : b ∉ starLeafVerts q ℓ hq hℓ := fun h =>
              Finset.disjoint_left.mp hdisjSR hbS (Finset.mem_union_right _ h)
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfL, ?_, ?_⟩)
            · have : ({a, b} : Finset _) ∩ S = {b} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor; · rintro ⟨rfl | rfl, hx⟩; exact absurd hx haS; rfl
                · rintro rfl; exact ⟨Or.inr rfl, hbS⟩
              rw [this]; simp
            · have : ({a, b} : Finset _) ∩ starLeafVerts q ℓ hq hℓ = {a} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor; · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hbNotL
                · rintro rfl; exact ⟨Or.inl rfl, haL⟩
              rw [this]; simp
          · exfalso
            have haR := (Finset.mem_union.mp haU).resolve_left haS
            have hbR := (Finset.mem_union.mp hbU).resolve_left hbS
            exact hInd {a, b} hfE fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
      have hH_le : H.card ≤ 2 * S.card + H_in.card + H_h.card := by
        have := (Finset.card_le_card hH_cov).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        omega
      have hhs_line : 2 * H_in.card + H_h.card + H_t.card ≤ 2 * (q - 2) * S.card := by
        have hsum_deg : (∑ v ∈ S, (lineEdges.filter (fun f => v ∈ f)).card) =
            ∑ f ∈ lineEdges, (f ∩ S).card := by
          calc (∑ v ∈ S, (lineEdges.filter (fun f => v ∈ f)).card)
              = ∑ v ∈ S, ∑ f ∈ lineEdges, if v ∈ f then 1 else 0 := by
                  refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.card_filter]
            _ = ∑ f ∈ lineEdges, ∑ v ∈ S, if v ∈ f then 1 else 0 := Finset.sum_comm
            _ = ∑ f ∈ lineEdges, (f ∩ S).card := by
                  refine Finset.sum_congr rfl fun f _ => ?_
                  rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
        have hsum_eq : (∑ v ∈ S, (lineEdges.filter (fun f => v ∈ f)).card) = 2 * (q - 2) * S.card := by
          calc (∑ v ∈ S, (lineEdges.filter (fun f => v ∈ f)).card)
              = ∑ _v ∈ S, 2 * (q - 2) := Finset.sum_congr rfl fun v hv => by
                  obtain ⟨e, rfl, hnotL⟩ := (hnonroot_iff v).mp (hS hv)
                  have heq : lineEdges.filter (fun f => Sum.inr e ∈ f) =
                      (starEdges q ℓ hq hℓ).filter (fun f => Sum.inr e ∈ f ∧ ¬ (∃ c, Sum.inl c ∈ f)) := by
                    ext f; simp only [lineEdges, Finset.mem_filter]; tauto
                  rw [heq]; exact hdeg_nonroot_line e hnotL
            _ = 2 * (q - 2) * S.card := by simp; ring
        have hd1 : Disjoint H_in H_h := by
          rw [Finset.disjoint_left]; intro f h1 h2
          have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
          have : (f ∩ S).card = 2 := by
            rw [Finset.inter_eq_left.mpr h1'.2]; exact hSim f (Finset.mem_filter.mp h1'.1).1
          omega
        have hd2 : Disjoint (H_in ∪ H_h) H_t := by
          rw [Finset.disjoint_left]; intro f h1 h2
          have h2' := Finset.mem_filter.mp h2
          rcases Finset.mem_union.mp h1 with h1a | h1b
          · have h1a' := Finset.mem_filter.mp h1a
            have : (f ∩ S).card = 2 := by
              rw [Finset.inter_eq_left.mpr h1a'.2]; exact hSim f (Finset.mem_filter.mp h1a'.1).1
            omega
          · have h1b' := Finset.mem_filter.mp h1b
            have hdisj_all : Disjoint (f ∩ S) (f ∩ starLeafVerts q ℓ hq hℓ) := by
              rw [Finset.disjoint_left]; intro v hv1 hv2
              exact Finset.disjoint_left.mp (Disjoint.mono_left hS Finset.sdiff_disjoint)
                (Finset.mem_inter.mp hv1).2 (Finset.mem_union_right _ (Finset.mem_inter.mp hv2).2)
            have hdisj_3 : Disjoint (f ∩ S ∪ f ∩ starLeafVerts q ℓ hq hℓ) (f ∩ (nonroots \ S)) := by
              rw [Finset.disjoint_left]; intro v hv1 hv2
              have hvNS := (Finset.mem_inter.mp hv2).2
              rcases Finset.mem_union.mp hv1 with ha | hb
              · exact (Finset.mem_sdiff.mp hvNS).2 (Finset.mem_inter.mp ha).2
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvNS).1).2
                  (Finset.mem_union_right _ (Finset.mem_inter.mp hb).2)
            have hsub_f : (f ∩ S) ∪ (f ∩ starLeafVerts q ℓ hq hℓ) ∪ (f ∩ (nonroots \ S)) ⊆ f :=
              Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
                Finset.inter_subset_left
            have hcard3 := Finset.card_le_card hsub_f
            rw [Finset.card_union_of_disjoint hdisj_3, Finset.card_union_of_disjoint hdisj_all,
              hSim f (Finset.mem_filter.mp h2'.1).1, h1b'.2.1, h1b'.2.2, h2'.2.2] at hcard3
            omega
        have hsub_tot : H_in ∪ H_h ∪ H_t ⊆ lineEdges :=
          Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            (Finset.filter_subset _ _)
        have hsum_ge : 2 * H_in.card + H_h.card + H_t.card ≤ ∑ f ∈ lineEdges, (f ∩ S).card := by
          calc 2 * H_in.card + H_h.card + H_t.card
              = (∑ f ∈ H_in, (f ∩ S).card) + (∑ f ∈ H_h, (f ∩ S).card) + (∑ f ∈ H_t, (f ∩ S).card) := by
                  have s1 : ∑ f ∈ H_in, (f ∩ S).card = 2 * H_in.card := by
                    calc ∑ f ∈ H_in, (f ∩ S).card = ∑ _f ∈ H_in, 2 := Finset.sum_congr rfl fun f hf => by
                          have h' := Finset.mem_filter.mp hf
                          rw [Finset.inter_eq_left.mpr h'.2]; exact hSim f (Finset.mem_filter.mp h'.1).1
                      _ = 2 * H_in.card := by simp; ring
                  have s2 : ∑ f ∈ H_h, (f ∩ S).card = H_h.card := by
                    calc ∑ f ∈ H_h, (f ∩ S).card = ∑ _f ∈ H_h, 1 := Finset.sum_congr rfl fun f hf =>
                          (Finset.mem_filter.mp hf).2.1
                      _ = H_h.card := by simp
                  have s3 : ∑ f ∈ H_t, (f ∩ S).card = H_t.card := by
                    calc ∑ f ∈ H_t, (f ∩ S).card = ∑ _f ∈ H_t, 1 := Finset.sum_congr rfl fun f hf =>
                          (Finset.mem_filter.mp hf).2.1
                      _ = H_t.card := by simp
                  rw [s1, s2, s3]
            _ = ∑ f ∈ H_in ∪ H_h ∪ H_t, (f ∩ S).card := by
                  rw [Finset.sum_union hd2, Finset.sum_union hd1]
            _ ≤ ∑ f ∈ lineEdges, (f ∩ S).card := Finset.sum_le_sum_of_subset hsub_tot
        omega
      -- Disjoint downward paths `(i, j, t)` in tree `0`!
      let zeroStep : Fin (q - 2) := ⟨0, by omega⟩
      let pathEdge (i : Fin (q - 1)) (j : Fin (q - 2)) (t : Fin (ℓ - 1)) : DEdge (q - 1) ℓ :=
        Sum.inl ⟨(0, ⟨t.1 + 1, by omega⟩, i, fun s : Fin (ℓ - 1) => if s.1 = 0 then j else zeroStep),
          fun s hs => by
            dsimp only at hs
            have hne : s.1 ≠ 0 := by omega
            simp [hne, zeroStep]⟩
      let pathVert (i : Fin (q - 1)) (j : Fin (q - 2)) (t : Fin (ℓ - 1)) : StarVert q ℓ :=
        Sum.inr (pathEdge i j t)
      have hpath_nonroot : ∀ i j t, pathVert i j t ∈ nonroots := by
        intro i j t
        rw [hnonroot_iff]
        refine ⟨pathEdge i j t, rfl, fun hL => ?_⟩
        have hinc := (mem_starLeafVerts_iff hq hℓ (pathEdge i j t)).mp hL
        rcases (mem_incDEdges_iff hd _ _).mp hinc with h0 | h1
        · dsimp only [pathEdge, dEdgeEnd0] at h0
          have hne0 : (⟨t.1 + 1, by omega⟩ : Fin ℓ).1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hne0, ↓reduceIte] at h0
          have := congrArg (fun x => x.2.1.1) h0; simp [treeRoot] at this
        · have := congrArg (fun x => x.2.1.1) h1; simp [pathEdge, dEdgeEnd1, treeRoot] at this
      have hpath_inj : ∀ i₁ j₁ t₁ i₂ j₂ t₂, pathEdge i₁ j₁ t₁ = pathEdge i₂ j₂ t₂ →
          i₁ = i₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
        intro i₁ j₁ t₁ i₂ j₂ t₂ heq
        have h1 := congrArg Subtype.val (Sum.inl.inj heq)
        have ht : t₁ = t₂ := Fin.ext (by have := congrArg (fun x => x.2.1.1) h1; simp at this; omega)
        have hi : i₁ = i₂ := congrArg (fun x => x.2.2.1) h1
        have hj : j₁ = j₂ := by
          have := congrFun (congrArg (fun x => x.2.2.2) h1) ⟨0, by omega⟩
          simpa using this
        exact ⟨hi, hj, ht⟩
      let t0 : Fin (ℓ - 1) := ⟨0, by omega⟩
      let pStart : Finset (Fin (q - 1) × Fin (q - 2)) :=
        Finset.univ.filter (fun p => pathVert p.1 p.2 t0 ∈ S)
      have hHh_le : H_h.card ≤ pStart.card := by
        let mkH (p : Fin (q - 1) × Fin (q - 2)) : Finset (StarVert q ℓ) :=
          {Sum.inr (Sum.inl ⟨(0, ⟨0, by omega⟩, p.1, zeroSteps hd), fun _ _ => rfl⟩), pathVert p.1 p.2 t0}
        have hsub : H_h ⊆ pStart.image mkH := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfL, hS1, hL1⟩
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS1
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hL1
          have hxS : x ∈ S := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
          have hxf : x ∈ f := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
          have hyL : y ∈ starLeafVerts q ℓ hq hℓ := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
          have hyf : y ∈ f := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).1
          rcases Finset.mem_image.mp hyL with ⟨i, _, rfl⟩
          obtain ⟨e, rfl, hnotL⟩ := (hnonroot_iff x).mp (hS hxS)
          let rootE : DEdge (q - 1) ℓ := Sum.inl ⟨(0, ⟨0, by omega⟩, i, zeroSteps hd), fun _ _ => rfl⟩
          have hne_yx : (Sum.inr rootE : StarVert q ℓ) ≠ Sum.inr e := fun h => hnotL (h ▸ hyL)
          have hf_eq : f = {Sum.inr rootE, Sum.inr e} := by
            refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_)
              (by rw [hSim f (Finset.mem_filter.mp hfL).1, Finset.card_pair hne_yx])).symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hfE := (Finset.mem_filter.mp hfL).1
          rcases (hstarEdges_iff f).mp hfE with ⟨e₁, e₂, _, heq_f, z, hz, h1, h2⟩ | ⟨c_sp, _, heq_f, _⟩
          · have hzne : z ≠ treeRoot hd 0 := (Finset.mem_erase.mp hz).1
            have hinc_both : rootE ∈ incDEdges hd z ∧ e ∈ incDEdges hd z := by
              rw [hf_eq, pair_eq_pair_iff] at heq_f
              rcases heq_f with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [Sum.inr.inj ha, Sum.inr.inj hb]; exact ⟨h1, h2⟩
              · rw [Sum.inr.inj ha, Sum.inr.inj hb]; exact ⟨h2, h1⟩
            have hz_eq : z = dEdgeEnd1 hd rootE := by
              rcases (mem_incDEdges_iff hd z rootE).mp hinc_both.1 with h0 | h1'
              · exact absurd (by simpa [rootE, dEdgeEnd0] using h0.symm) hzne
              · exact h1'.symm
            have hex_j : ∃ j : Fin (q - 2), e = pathEdge i j t0 := by
              cases e with
              | inl t =>
                rcases t with ⟨⟨c', k', i', f'⟩, hf'⟩
                rcases (mem_incDEdges_iff hd z _).mp hinc_both.2 with h0 | h1'
                · rw [hz_eq] at h0
                  dsimp only [dEdgeEnd0, dEdgeEnd1, rootE] at h0
                  split_ifs at h0 with hk'0
                  · exfalso; have := congrArg (fun x => x.2.1.1) h0; simp [treeRoot] at this
                  · have hc' : c' = 0 := congrArg Prod.fst h0
                    have hk' : k' = ⟨1, by omega⟩ := Fin.ext (by have := congrArg (fun x => x.2.1.1) h0; simp at this; exact this)
                    have hi' : i' = i := congrArg (fun x => x.2.2.1) h0
                    subst hc'; subst hk'; subst hi'
                    refine ⟨f' ⟨0, by omega⟩, ?_⟩
                    congr 1; refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))))
                    by_cases hs0 : s.1 = 0
                    · simp only [hs0, ↓reduceIte]; congr 1; exact Fin.ext hs0
                    · simp only [hs0, ↓reduceIte]
                      exact Fin.ext (hf' s (by simp; omega))
                · exfalso
                  rw [hz_eq] at h1'
                  dsimp only [dEdgeEnd1, rootE] at h1'
                  have hc' : c' = 0 := congrArg Prod.fst h1'
                  have hk' : k' = ⟨0, by omega⟩ := Fin.succ_injective _ (congrArg (fun x => x.2.1) h1')
                  have hi' : i' = i := congrArg (fun x => x.2.2.1) h1'
                  have hf'eq : f' = zeroSteps hd := congrArg (fun x => x.2.2.2) h1'
                  subst hc'; subst hk'; subst hi'; subst hf'eq
                  exact hne_yx rfl
              | inr p =>
                exfalso
                rcases (mem_incDEdges_iff hd z _).mp hinc_both.2 with h0 | h1'
                · rw [hz_eq] at h0; have := congrArg (fun x : DNode (q - 1) ℓ => x.2.1.1) h0
                  simp [dEdgeEnd0, dEdgeEnd1, rootE] at this; omega
                · rw [hz_eq] at h1'; have := congrArg (fun x : DNode (q - 1) ℓ => x.2.1.1) h1'
                  simp [dEdgeEnd1, rootE] at this; omega
            obtain ⟨j, rfl⟩ := hex_j
            refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, ?_⟩
            dsimp only [mkH]; rw [hf_eq]
          · exfalso; exact (Finset.mem_filter.mp hfL).2 ⟨c_sp, by rw [heq_f]; simp⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      let pSet (p : Fin (q - 1) × Fin (q - 2)) : Finset (StarVert q ℓ) :=
        (Finset.univ : Finset (Fin (ℓ - 1))).image (pathVert p.1 p.2)
      let pFull := pStart.filter (fun p => pSet p ⊆ S)
      let pExit := pStart.filter (fun p => ¬ (pSet p ⊆ S))
      have hpFull_bound : (ℓ - 1) * pFull.card ≤ S.card := by
        have hdisj : Set.PairwiseDisjoint (↑pFull : Set (Fin (q - 1) × Fin (q - 2))) pSet := by
          intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv1 hv2
          rcases Finset.mem_image.mp hv1 with ⟨t₁, _, rfl⟩
          rcases Finset.mem_image.mp hv2 with ⟨t₂, _, heq⟩
          obtain ⟨hi, hj, _⟩ := hpath_inj _ _ _ _ _ _ (Sum.inr.inj heq)
          exact hne (Prod.ext hi.symm hj.symm)
        have hsub : pFull.biUnion pSet ⊆ S := Finset.biUnion_subset.mpr fun p hp => (Finset.mem_filter.mp hp).2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_biUnion hdisj] at hcard
        have hsum : (∑ p ∈ pFull, (pSet p).card) = (ℓ - 1) * pFull.card := by
          calc (∑ p ∈ pFull, (pSet p).card)
              = ∑ _p ∈ pFull, (ℓ - 1) := Finset.sum_congr rfl fun p _ => by
                  dsimp only [pSet]
                  rw [Finset.card_image_of_injective _ (fun t₁ t₂ heq =>
                    (hpath_inj _ _ _ _ _ _ (Sum.inr.inj heq)).2.2)]
                  simp
            _ = (ℓ - 1) * pFull.card := by simp; ring
        omega
      have hpExit_bound : pExit.card ≤ H_t.card := by
        have hex : ∀ p ∈ pExit, ∃ t : Fin (ℓ - 1), 0 < t.1 ∧
            pathVert p.1 p.2 ⟨t.1 - 1, by omega⟩ ∈ S ∧ pathVert p.1 p.2 t ∉ S := by
          intro p hp
          have hp0 : pathVert p.1 p.2 t0 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hnot := (Finset.mem_filter.mp hp).2
          have hne : (Finset.univ.filter (fun t : Fin (ℓ - 1) => pathVert p.1 p.2 t ∉ S)).Nonempty := by
            obtain ⟨v, hvP, hvnot⟩ := Finset.not_subset.mp hnot
            rcases Finset.mem_image.mp hvP with ⟨t, _, rfl⟩
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnot⟩⟩
          let k := (Finset.univ.filter (fun t : Fin (ℓ - 1) => pathVert p.1 p.2 t ∉ S)).min' hne
          have hk_not : pathVert p.1 p.2 k ∉ S := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hk_pos : 0 < k.1 := by
            by_contra h0
            have hk0 : k = t0 := Fin.ext (by simp [t0]; omega)
            exact hk_not (hk0 ▸ hp0)
          have hprev : pathVert p.1 p.2 ⟨k.1 - 1, by omega⟩ ∈ S := by
            by_contra hnotp
            have hle := Finset.min'_le (Finset.univ.filter (fun t : Fin (ℓ - 1) => pathVert p.1 p.2 t ∉ S))
              (⟨k.1 - 1, by omega⟩ : Fin (ℓ - 1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotp⟩)
            change k.1 ≤ k.1 - 1 at hle; omega
          exact ⟨k, hk_pos, hprev, hk_not⟩
        let pickF (p : Fin (q - 1) × Fin (q - 2)) : Finset (StarVert q ℓ) :=
          if hp : p ∈ pExit then
            let t := Classical.choose (hex p hp)
            {pathVert p.1 p.2 ⟨t.1 - 1, by omega⟩, pathVert p.1 p.2 t}
          else ∅
        have hspec : ∀ p ∈ pExit, pickF p ∈ H_t := by
          intro p hp
          simp only [pickF, hp, ↓reduceDIte]
          set t := Classical.choose (hex p hp)
          obtain ⟨htpos, hin, hout⟩ := Classical.choose_spec (hex p hp)
          let tPrev : Fin (ℓ - 1) := ⟨t.1 - 1, by omega⟩
          have hne_t : tPrev ≠ t := fun h => by have := congrArg Fin.val h; simp [tPrev] at this; omega
          have hne_e : pathEdge p.1 p.2 tPrev ≠ pathEdge p.1 p.2 t := fun h =>
            hne_t (hpath_inj _ _ _ _ _ _ h).2.2
          let z := dEdgeEnd1 hd (pathEdge p.1 p.2 tPrev)
          have hzne : z ≠ treeRoot hd 0 := by
            intro h; have := congrArg (fun x => x.2.1.1) h; simp [z, pathEdge, dEdgeEnd1, treeRoot] at this
          have hshare : dEdgeEnd0 hd (pathEdge p.1 p.2 t) = z := by
            dsimp only [z, pathEdge, dEdgeEnd0, dEdgeEnd1, tPrev]
            have hne0 : t.1 + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [hne0, ↓reduceIte]
            refine Prod.ext rfl (Prod.ext (Fin.ext (by simp; omega)) (Prod.ext rfl (funext fun s => ?_)))
            by_cases hs0 : s.1 = 0
            · have hne_t0 : t.1 ≠ 0 := by omega
              simp [hs0, hne_t0]
            · simp [hs0, zeroStep]
          have hfE : ({pathVert p.1 p.2 tPrev, pathVert p.1 p.2 t} : Finset (StarVert q ℓ)) ∈ starEdges q ℓ hq hℓ := by
            rw [hstarEdges_iff]
            left
            exact ⟨pathEdge p.1 p.2 tPrev, pathEdge p.1 p.2 t, hne_e, rfl, z,
              Finset.mem_erase.mpr ⟨hzne, (dEdgeEnds_valid hd hℓ _).2⟩,
              (mem_incDEdges_iff hd z _).mpr (Or.inr rfl),
              (mem_incDEdges_iff hd z _).mpr (Or.inl hshare)⟩
          have hfL : ({pathVert p.1 p.2 tPrev, pathVert p.1 p.2 t} : Finset (StarVert q ℓ)) ∈ lineEdges := by
            refine Finset.mem_filter.mpr ⟨hfE, ?_⟩
            rintro ⟨c, hc⟩; simp [pathVert] at hc
          refine Finset.mem_filter.mpr ⟨hfL, ?_, ?_⟩
          · have : ({pathVert p.1 p.2 tPrev, pathVert p.1 p.2 t} : Finset _) ∩ S = {pathVert p.1 p.2 tPrev} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor; · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hout
              · rintro rfl; exact ⟨Or.inl rfl, hin⟩
            rw [this]; simp
          · have : ({pathVert p.1 p.2 tPrev, pathVert p.1 p.2 t} : Finset _) ∩ (nonroots \ S) = {pathVert p.1 p.2 t} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
              constructor; · rintro ⟨rfl | rfl, _, hxnot⟩; exact absurd hin hxnot; rfl
              · rintro rfl; exact ⟨Or.inr rfl, hpath_nonroot p.1 p.2 t, hout⟩
            rw [this]; simp
        have hinj : Set.InjOn pickF ↑pExit := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe] at hp₁ hp₂
          simp only [pickF, hp₁, hp₂, ↓reduceDIte, pair_eq_pair_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            (obtain ⟨hi, hj, _⟩ := hpath_inj _ _ _ _ _ _ (Sum.inr.inj h1); exact Prod.ext hi hj)
        calc pExit.card = (pExit.image pickF).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ H_t.card := Finset.card_le_card (Finset.image_subset_iff.mpr hspec)
      have hpSplit : pFull.card + pExit.card = pStart.card :=
        card_filter_add_not pStart (fun p => pSet p ⊆ S)
      have hpath : (ℓ - 1) * H_h.card ≤ (ℓ - 1) * H_t.card + S.card := by
        have h1 : (ℓ - 1) * H_h.card ≤ (ℓ - 1) * pStart.card := Nat.mul_le_mul_left (ℓ - 1) hHh_le
        have h2 : (ℓ - 1) * pExit.card ≤ (ℓ - 1) * H_t.card := Nat.mul_le_mul_left (ℓ - 1) hpExit_bound
        nlinarith
      have h2e : 2 * H.card + H_t.card ≤ 2 * q * S.card + H_h.card := by
        have hq_id : 2 * (q - 2) * S.card + 4 * S.card = 2 * q * S.card := by
          zify [show 2 ≤ q by omega]; ring
        omega
      exact star_transformer_rooted_bound q ℓ S.card H.card H_h.card H_t.card hℓ h2e hpath
    constructor
    · intro H hH
      let S := vertsOf H \ starRoots q ℓ hq hℓ
      have hS : S ⊆ nonroots := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
      have hH_sub : H ⊆ (starEdges q ℓ hq hℓ).filter (fun f => f ⊆ S ∪ starRoots q ℓ hq hℓ) := fun f hf =>
        Finset.mem_filter.mpr ⟨hH hf, fun v hv => by
          by_cases hvR : v ∈ starRoots q ℓ hq hℓ
          · exact Finset.mem_union_right _ hvR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hvR⟩)⟩
      exact (Nat.mul_le_mul_left (2 * (ℓ - 1)) (Finset.card_le_card hH_sub)).trans (hrooted_S S hS)
    · intro H hH hV3
      let R0 := vertsOf H ∩ starRoots q ℓ hq hℓ
      let S := vertsOf H \ starRoots q ℓ hq hℓ
      have hS : S ⊆ nonroots := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
      have hVsplit : R0.card + S.card = (vertsOf H).card := by
        rw [Nat.add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
          Finset.sdiff_union_inter]
      by_cases hR2 : 2 ≤ R0.card
      · have hH_sub : H ⊆ (starEdges q ℓ hq hℓ).filter (fun f => f ⊆ S ∪ starRoots q ℓ hq hℓ) := fun f hf =>
          Finset.mem_filter.mpr ⟨hH hf, fun v hv => by
            by_cases hvR : v ∈ starRoots q ℓ hq hℓ
            · exact Finset.mem_union_right _ hvR
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hvR⟩)⟩
        have hrb := (Nat.mul_le_mul_left (2 * (ℓ - 1)) (Finset.card_le_card hH_sub)).trans (hrooted_S S hS)
        have hSle : S.card ≤ (vertsOf H).card - 2 := by omega
        have h1 := Nat.mul_le_mul_left (2 * q * (ℓ - 1) + 1) hSle
        omega
      · have hSimple_H : 2 * H.card ≤ (R0.card + S.card) * (R0.card + S.card - 1) := by
          rw [hVsplit]
          have hsub : H ⊆ (vertsOf H).powersetCard 2 := fun f hf =>
            Finset.mem_powersetCard.mpr ⟨fun v hv => mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hSim f (hH hf)⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
          have heven : 2 ∣ (vertsOf H).card * ((vertsOf H).card - 1) :=
            Nat.even_mul_pred_self (vertsOf H).card |>.two_dvd
          omega
        have hDeg_H : H.card ≤ (q - 2) * S.card + R0.card * S.card := by
          let H_in := H.filter (fun f => f ⊆ S)
          let H_cr := H.filter (fun f => ¬ (f ⊆ S))
          have hsplit : H.card = H_in.card + H_cr.card :=
            (card_filter_add_not H (fun f => f ⊆ S)).symm
          have hHin_le : H_in.card ≤ (q - 2) * S.card := by
            have hhs : ∑ v ∈ S, degOf H_in v = 2 * H_in.card :=
              handshaking_simple (fun f hf => hSim f (hH (Finset.mem_filter.mp hf).1))
                (fun v hv => by rcases mem_vertsOf_iff.mp hv with ⟨f, hf, hvf⟩; exact (Finset.mem_filter.mp hf).2 hvf)
            have hsum_le : ∑ v ∈ S, degOf H_in v ≤ 2 * (q - 2) * S.card := by
              calc ∑ v ∈ S, degOf H_in v
                  ≤ ∑ _v ∈ S, 2 * (q - 2) := Finset.sum_le_sum fun v hv => by
                      obtain ⟨e, rfl, hnotL⟩ := (hnonroot_iff v).mp (hS hv)
                      have hsub : H_in.filter (fun f => Sum.inr e ∈ f) ⊆
                          (starEdges q ℓ hq hℓ).filter (fun f => Sum.inr e ∈ f ∧ ¬ (∃ c, Sum.inl c ∈ f)) := by
                        intro f hf
                        rcases Finset.mem_filter.mp hf with ⟨hfIn, hmem⟩
                        rcases Finset.mem_filter.mp hfIn with ⟨hfH, hfS⟩
                        refine Finset.mem_filter.mpr ⟨hH hfH, hmem, fun ⟨c, hc⟩ => ?_⟩
                        exact (Finset.mem_sdiff.mp (hS (hfS hc))).2 (Finset.mem_union_left _ (by fin_cases c <;> simp))
                      exact (Finset.card_le_card hsub).trans (hdeg_nonroot_line e hnotL).le
                _ = 2 * (q - 2) * S.card := by simp; ring
            have hmul2 : 2 * (q - 2) * S.card = 2 * ((q - 2) * S.card) := by ring
            omega
          have hHcr_le : H_cr.card ≤ R0.card * S.card := by
            have hsub : H_cr ⊆ (R0 ×ˢ S).image (fun p => ({p.1, p.2} : Finset (StarVert q ℓ))) := by
              intro f hf
              rcases Finset.mem_filter.mp hf with ⟨hfH, hnotS⟩
              obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hSim f (hH hfH))
              have haV : a ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨{a, b}, hfH, by simp⟩
              have hbV : b ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨{a, b}, hfH, by simp⟩
              have hnotR := hInd {a, b} (hH hfH)
              by_cases haS : a ∈ S
              · have hbR : b ∈ starRoots q ℓ hq hℓ := by
                  by_contra hnotR_b
                  exact hnotS fun x hx => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact haS
                    · exact Finset.mem_sdiff.mpr ⟨hbV, hnotR_b⟩
                exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hbV, hbR⟩, haS⟩,
                  Finset.pair_comm b a⟩
              · have haR : a ∈ starRoots q ℓ hq hℓ := by
                  by_contra hnotR_a
                  exact haS (Finset.mem_sdiff.mpr ⟨haV, hnotR_a⟩)
                have hbS : b ∈ S := by
                  by_contra hnotS_b
                  have hbR : b ∈ starRoots q ℓ hq hℓ := by
                    by_contra hnotR_b
                    exact hnotS_b (Finset.mem_sdiff.mpr ⟨hbV, hnotR_b⟩)
                  exact hnotR fun x hx => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> assumption
                exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨haV, haR⟩, hbS⟩, rfl⟩
            calc H_cr.card ≤ ((R0 ×ˢ S).image _).card := Finset.card_le_card hsub
              _ ≤ (R0 ×ˢ S).card := Finset.card_image_le
              _ = R0.card * S.card := Finset.card_product _ _
          omega
        have hord := star_transformer_ordinary_bound_le_one_root q R0.card S.card H.card
          (by omega) (by omega) (by omega) hSimple_H hDeg_H
        rw [hVsplit] at hord
        have hmul := Nat.mul_le_mul_left (2 * (ℓ - 1)) hord
        nlinarith
  exact ⟨hSim, hInd, hDisj0, hDisj1, hB0, hB1, hDens⟩

/-- Instantiate a depth-`ℓ` star transformer on `ℕ` for centers `u ≠ v` and `d`-leaf set `L_leaves`. -/
theorem exists_star_transformer_nat {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ)
    {u v : ℕ} (huv : u ≠ v) (L_leaves used : Finset ℕ)
    (hLcard : L_leaves.card = q - 1)
    (huNotL : u ∉ L_leaves) (hvNotL : v ∉ L_leaves)
    (hSubUsed : ({u, v} ∪ L_leaves) ⊆ used) :
    let E_star_u : Finset (Finset ℕ) := L_leaves.image (fun w => ({u, w} : Finset ℕ))
    let E_star_v : Finset (Finset ℕ) := L_leaves.image (fun w => ({v, w} : Finset ℕ))
    let R : Finset ℕ := {u, v} ∪ L_leaves
    ∃ (E_T B_u B_v : Finset (Finset ℕ)),
      IsSimpleEdgeSet E_T ∧
      (∀ e ∈ E_T, ¬ (e ⊆ R)) ∧
      Disjoint E_T E_star_u ∧
      Disjoint E_T E_star_v ∧
      Disjoint (vertsOf E_T \ R) used ∧
      IsKqDecomp q (E_T ∪ E_star_u) B_u ∧
      IsKqDecomp q (E_T ∪ E_star_v) B_v ∧
      HasRooted2Density E_T R (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
  classical
  intro E_star_u E_star_v R
  have hd : 3 ≤ q - 1 := by omega
  let eL : Fin (q - 1) ≃ L_leaves :=
    (Fin.castOrderIso hLcard.symm).toEquiv.trans L_leaves.equivFin.symm
  let g : StarVert q ℓ → ℕ := fun x =>
    match x with
    | Sum.inl 0 => u
    | Sum.inl 1 => v
    | Sum.inr (Sum.inl ⟨(_, _, i, _), _⟩) => (eL i).1
    | Sum.inr (Sum.inr _) => 0
  have hg_inj : Set.InjOn g ↑(starRoots q ℓ hq hℓ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, starRoots] at hx hy
    rcases Finset.mem_union.mp hx with hx0 | hxL <;> rcases Finset.mem_union.mp hy with hy0 | hyL
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
      rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
      · rfl
      · exact absurd hxy huv
      · exact absurd hxy huv.symm
      · rfl
    · rcases Finset.mem_image.mp hyL with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases hx0 with rfl | rfl
      · dsimp only [g] at hxy; exact absurd (hxy ▸ (eL i).2) huNotL
      · dsimp only [g] at hxy; exact absurd (hxy ▸ (eL i).2) hvNotL
    · rcases Finset.mem_image.mp hxL with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy0
      rcases hy0 with rfl | rfl
      · dsimp only [g] at hxy; exact absurd (hxy.symm ▸ (eL i).2) huNotL
      · dsimp only [g] at hxy; exact absurd (hxy.symm ▸ (eL i).2) hvNotL
    · rcases Finset.mem_image.mp hxL with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hyL with ⟨i₂, _, rfl⟩
      have hi : i₁ = i₂ := eL.injective (Subtype.ext hxy)
      subst hi; rfl
  have hg_mem : ∀ x ∈ starRoots q ℓ hq hℓ, g x ∈ used := by
    intro x hx
    rw [starRoots] at hx
    refine hSubUsed ?_
    rcases Finset.mem_union.mp hx with h0 | hL
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl <;> simp [g]
    · rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
      exact Finset.mem_union_right _ (eL i).2
  obtain ⟨f, hfinj, hfR, hdisj⟩ := exists_fresh_embedding (starRoots q ℓ hq hℓ) used g hg_inj hg_mem
  have hf0 : f (Sum.inl 0) = u := hfR (Sum.inl 0) (Finset.mem_union_left _ (by simp))
  have hf1 : f (Sum.inl 1) = v := hfR (Sum.inl 1) (Finset.mem_union_left _ (by simp))
  have hfL_img : (starLeafVerts q ℓ hq hℓ).image f = L_leaves := by
    ext w
    simp only [starLeafVerts, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : (Sum.inr (Sum.inl ⟨(0, ⟨0, by omega⟩, i, zeroSteps hd), fun _ _ => rfl⟩) : StarVert q ℓ) ∈
          starRoots q ℓ hq hℓ :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [hfR _ hmem]; exact (eL i).2
    · intro hw
      refine ⟨eL.symm ⟨w, hw⟩, ?_⟩
      have hmem : (Sum.inr (Sum.inl ⟨(0, ⟨0, by omega⟩, eL.symm ⟨w, hw⟩, zeroSteps hd), fun _ _ => rfl⟩) : StarVert q ℓ) ∈
          starRoots q ℓ hq hℓ :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [hfR _ hmem]; simp [g]
  have hR_img : (starRoots q ℓ hq hℓ).image f = R := by
    dsimp only [starRoots, R]
    rw [Finset.image_union, hfL_img]
    simp [hf0, hf1]
  have hSu_img : mapEdges f (centerStarEdges q ℓ hq hℓ 0) = E_star_u := by
    dsimp only [mapEdges, centerStarEdges, E_star_u]
    rw [← hfL_img, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    simp [hf0]
  have hSv_img : mapEdges f (centerStarEdges q ℓ hq hℓ 1) = E_star_v := by
    dsimp only [mapEdges, centerStarEdges, E_star_v]
    rw [← hfL_img, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    simp [hf1]
  obtain ⟨hSim, hInd, hD0, hD1, hB0, hB1, hDens⟩ := star_transformer_properties hq hℓ
  refine ⟨mapEdges f (starEdges q ℓ hq hℓ), mapEdges f (starDecomp q ℓ hq 1),
    mapEdges f (starDecomp q ℓ hq 0),
    mapEdges_simple f hfinj hSim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hsub
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    refine hInd e' he' fun x hx => ?_
    have hfx : f x ∈ R := hsub (Finset.mem_image_of_mem f hx)
    rw [← hR_img] at hfx
    rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
    exact (hfinj hfy) ▸ hy
  · rw [← hSu_img, Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, heq⟩
    exact Finset.disjoint_left.mp hD0 he₁ ((Finset.image_injective hfinj heq) ▸ he₂)
  · rw [← hSv_img, Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, heq⟩
    exact Finset.disjoint_left.mp hD1 he₁ ((Finset.image_injective hfinj heq) ▸ he₂)
  · rw [mapEdges_vertsOf, ← hR_img, ← image_sdiff_inj f hfinj]
    exact Disjoint.mono_left (Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl)) hdisj
  · have h := mapEdges_isKqDecomp f hfinj hB1
    rwa [mapEdges_union, hSu_img] at h
  · have h := mapEdges_isKqDecomp f hfinj hB0
    rwa [mapEdges_union, hSv_img] at h
  · have h := mapEdges_hasRooted2Density f hfinj hDens
    rwa [hR_img] at h

end DKPAbsorberBarrier.StarTransformer
