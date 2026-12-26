module

public import DKPAbsorberBarrier.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Tactic

/-!
# Multiset Signed-Family Shadow, Boundary, and Simultaneous Twin-Merge Induction (§§1–3)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Implements the multiset signed-family framework shared by the sharp closed-trade proofs at
`q = 4` and `q = 5`:
- Ordered-pair shadow `ordPairCount B x y` (which equals `m_B(x) m_B(y)` for `x ≠ y` and
  `m_B(x)(m_B(x) - 1) = 2 * C(m_B(x), 2)` for `x = y`), avoiding integer division by `2`
  while making vertex merging strictly linear across loops and non-loops simultaneously;
- Degree and total-mass identities, balance of closed families, exclusion of identical
  opposite blocks, and exact twin-pair boundary formulas;
- Simultaneous induction twin-merge steps for open families (`open_twin_merge_step`, §2.1)
  and minimal closed families (`closed_twin_merge_step`, §2.2), valid for all `q ≥ 4`;
- Maximal disjoint twin-pair extraction, residual-family overlap bound `(A ∩ B).card ≤ q - 2`,
  multiplicity-2 nonroot structure, and the low-vertex intersection sum bound `d ≤ |A₁' ∩ B₁'| + |A₁' ∩ B₂'|` (§3);
- Conversion of any edge-connected simple closed `K_q`-trade on an arbitrary `[DecidableEq V]`
  type into a minimal closed uniform multiset family on `ℕ`.
-/

@[expose] public section

namespace DKPAbsorberBarrier.MultisetTrade

open Finset

/-- A signed block is a sign (`true` = `+1`, `false` = `-1`) paired with a multiset of vertices. -/
abbrev SignedBlock := Bool × Multiset ℕ

/-- A signed family of multiset blocks. -/
abbrev SignedFamily := Multiset SignedBlock

/-- Integer sign of a boolean orientation. -/
def signVal (s : Bool) : ℤ := if s then 1 else -1

/-- Ordered-pair shadow count of block `B` at `(x, y)`:
`m_B(x) * (m_B(x) - 1)` on the diagonal `x = y`, and `m_B(x) * m_B(y)` off-diagonal. -/
def ordPairCount (B : Multiset ℕ) (x y : ℕ) : ℤ :=
  if x = y then (B.count x : ℤ) * ((B.count x : ℤ) - 1)
  else (B.count x : ℤ) * (B.count y : ℤ)

/-- Signed boundary of a family `F` at ordered pair `(x, y)`. -/
def boundary (F : SignedFamily) (x y : ℕ) : ℤ :=
  (F.map (fun sb => signVal sb.1 * ordPairCount sb.2 x y)).sum

/-- Signed total multiplicity of vertex `x` in `F`. -/
def signedCount (F : SignedFamily) (x : ℕ) : ℤ :=
  (F.map (fun sb => signVal sb.1 * (sb.2.count x : ℤ))).sum

/-- Positive multiplicity of vertex `x` in `F`. -/
def posCount (F : SignedFamily) (x : ℕ) : ℕ :=
  (F.map (fun sb => if sb.1 then sb.2.count x else 0)).sum

/-- Negative multiplicity of vertex `x` in `F`. -/
def negCount (F : SignedFamily) (x : ℕ) : ℕ :=
  (F.map (fun sb => if sb.1 then 0 else sb.2.count x)).sum

/-- Signed block count `|F⁺| - |F⁻|`. -/
def signedCard (F : SignedFamily) : ℤ :=
  (F.map (fun sb => signVal sb.1)).sum

/-- All blocks in `F` have cardinality `q`. -/
def IsUniform (q : ℕ) (F : SignedFamily) : Prop :=
  ∀ sb ∈ F, sb.2.card = q

/-- Set of vertices actually used in `F`. -/
def usedVerts (F : SignedFamily) : Finset ℕ :=
  F.toFinset.biUnion (fun sb => sb.2.toFinset)

/-- `F` is closed iff its boundary vanishes identically. -/
def IsClosed (F : SignedFamily) : Prop :=
  ∀ x y, boundary F x y = 0

/-- `F` is a minimal closed family iff it is nonempty, closed, and has no proper nonempty closed subfamily. -/
def IsMinimalClosed (F : SignedFamily) : Prop :=
  F ≠ 0 ∧ IsClosed F ∧ ∀ G, G ≤ F → G ≠ 0 → IsClosed G → G = F

/-- `F` has no nonempty closed subfamily (including itself). -/
def HasNoClosedSub (F : SignedFamily) : Prop :=
  ∀ G, G ≤ F → G ≠ 0 → ¬ IsClosed G

/-- The boundary of `F` is supported on pairs within `R` (loops included). -/
def BdrySupp (F : SignedFamily) (R : Finset ℕ) : Prop :=
  ∀ x y, (x ∉ R ∨ y ∉ R) → boundary F x y = 0

/-- Vertex merging function sending `b ↦ a` and fixing all other vertices. -/
def mergeFn (a b : ℕ) (x : ℕ) : ℕ :=
  if x = b then a else x

/-- Image of a signed family under merging `b` into `a`. -/
def mergeFamily (a b : ℕ) (F : SignedFamily) : SignedFamily :=
  F.map (fun sb => (sb.1, sb.2.map (mergeFn a b)))

/-- Doubled parity adjustment `2 * η_q(n)`: `3` when `q = 4` and `n` is odd, and `4` otherwise. -/
def eta2 (q n : ℕ) : ℕ :=
  if q = 4 ∧ Odd n then 3 else 4

/-- A canonical twin pair descriptor `(W, a, b)` with `a ≠ b` produces `+(W + {a})` and `-(W + {b})`. -/
def twinPairBlocks (W : Multiset ℕ) (a b : ℕ) : SignedFamily :=
  {(true, W + {a}), (false, W + {b})}

/-- Expansion of a multiset of twin descriptors into a signed family. -/
def twinFamily (T : Multiset (Multiset ℕ × ℕ × ℕ)) : SignedFamily :=
  T.bind (fun t => twinPairBlocks t.1 t.2.1 t.2.2)

/-- `F` contains an identical opposite pair of blocks. -/
def HasIdenticalOpp (F : SignedFamily) : Prop :=
  ∃ B : Multiset ℕ, (true, B) ∈ F ∧ (false, B) ∈ F

/-- `F` contains a twin pair with apices `a ≠ b`. -/
def HasTwinWith (F : SignedFamily) (W : Multiset ℕ) (a b : ℕ) : Prop :=
  a ≠ b ∧ (true, W + {a}) ∈ F ∧ (false, W + {b}) ∈ F

/-! ### Section 1: Basic Shadow, Boundary, Degree, Mass, and Merge Identities -/

/-- Helper: if `f` vanishes on every element of a multiset `M`, then `(M.map f).sum = 0`. -/
lemma multiset_map_sum_eq_zero {α : Type*} {M : Multiset α} {f : α → ℤ}
    (h : ∀ x ∈ M, f x = 0) : (M.map f).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, h x (Multiset.mem_cons_self _ _), zero_add]
    exact ih fun y hy => h y (Multiset.mem_cons_of_mem hy)

/-- Helper: `F - G ≤ F.erase x` whenever `x ∈ G`. -/
lemma multiset_sub_le_erase {α : Type*} [DecidableEq α] {F G : Multiset α} {x : α} (hx : x ∈ G) :
    F - G ≤ F.erase x := by
  rw [Multiset.le_iff_count]
  intro y
  rw [Multiset.count_sub]
  by_cases hyx : y = x
  · subst hyx
    have hpos : 0 < G.count y := Multiset.count_pos.mpr hx
    rw [Multiset.count_erase_self]
    omega
  · rw [Multiset.count_erase_of_ne hyx]
    omega

/-- Helper: `F - G₁ ≤ F - G₂` whenever `G₂ ≤ G₁`. -/
lemma multiset_sub_le_sub_left {α : Type*} [DecidableEq α] {F G₁ G₂ : Multiset α} (h : G₂ ≤ G₁) :
    F - G₁ ≤ F - G₂ := by
  rw [Multiset.le_iff_count] at h ⊢
  intro y
  rw [Multiset.count_sub, Multiset.count_sub]
  have := h y
  omega

/-- Helper: membership in a list sum of multisets. -/
lemma mem_list_sum_multiset {α : Type*} {L : List (Multiset α)} {x : α} (hx : x ∈ L.sum) :
    ∃ M ∈ L, x ∈ M := by
  induction L with
  | nil => simp at hx
  | cons M L ih =>
    rw [List.sum_cons, Multiset.mem_add] at hx
    rcases hx with hxM | hxL
    · exact ⟨M, List.mem_cons_self .., hxM⟩
    · rcases ih hxL with ⟨N, hNL, hxN⟩
      exact ⟨N, List.mem_cons_of_mem _ hNL, hxN⟩

/-- Helper: sum of a list indexed by `Fin L.length`. -/
lemma list_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] (L : List α) :
    L.sum = ∑ i : Fin L.length, L[i] :=
  (Fin.sum_univ_getElem L).symm

/-- Helper: cardinality of a list sum of multisets. -/
lemma card_list_sum {α : Type*} (L : List (Multiset α)) :
    L.sum.card = ∑ i : Fin L.length, L[i].card := by
  have h : L.sum.card = (L.map Multiset.card).sum := by
    induction L with
    | nil => simp
    | cons x xs ih => simp [Multiset.card_add, ih]
  rw [h, list_sum_eq_fin_sum]
  refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_
  simp

lemma boundary_pair (sb₁ sb₂ : SignedBlock) (x y : ℕ) :
    boundary {sb₁, sb₂} x y =
      signVal sb₁.1 * ordPairCount sb₁.2 x y + signVal sb₂.1 * ordPairCount sb₂.2 x y := by
  simp [boundary, Multiset.insert_eq_cons]

lemma boundary_four (s₁ s₂ s₃ s₄ : SignedBlock) (x y : ℕ) :
    boundary {s₁, s₂, s₃, s₄} x y =
      signVal s₁.1 * ordPairCount s₁.2 x y + signVal s₂.1 * ordPairCount s₂.2 x y +
      signVal s₃.1 * ordPairCount s₃.2 x y + signVal s₄.1 * ordPairCount s₄.2 x y := by
  simp [boundary, Multiset.insert_eq_cons]
  ring

lemma card_inter_eq_sum_boole {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B).card = ∑ x ∈ B, if x ∈ A then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp [and_comm]

lemma card_sdiff_eq_sum_boole {α : Type*} [DecidableEq α] (A B C : Finset α)
    (h : A \ B ⊆ C) (hB : Disjoint C B) :
    (A \ B).card = ∑ x ∈ C, if x ∈ A then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_filter]
  exact ⟨fun hx => ⟨h (Finset.mem_sdiff.mpr hx), hx.1⟩,
    fun hx => ⟨hx.2, Finset.disjoint_left.mp hB hx.1⟩⟩

lemma signVal_neg (s : Bool) : signVal (!s) = -signVal s := by
  cases s <;> rfl

lemma ordPairCount_comm (B : Multiset ℕ) (x y : ℕ) :
    ordPairCount B x y = ordPairCount B y x := by
  unfold ordPairCount
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h', mul_comm]

lemma ordPairCount_zero_of_not_mem {B : Multiset ℕ} {x y : ℕ} (hx : x ∉ B) :
    ordPairCount B x y = 0 := by
  have hc : B.count x = 0 := Multiset.count_eq_zero.mpr hx
  unfold ordPairCount
  split_ifs <;> simp [hc]

lemma boundary_zero (x y : ℕ) : boundary 0 x y = 0 := by
  simp [boundary]

lemma boundary_add (F₁ F₂ : SignedFamily) (x y : ℕ) :
    boundary (F₁ + F₂) x y = boundary F₁ x y + boundary F₂ x y := by
  simp [boundary, Multiset.map_add, Multiset.sum_add]

lemma boundary_singleton (sb : SignedBlock) (x y : ℕ) :
    boundary {sb} x y = signVal sb.1 * ordPairCount sb.2 x y := by
  simp [boundary]

lemma boundary_comm (F : SignedFamily) (x y : ℕ) :
    boundary F x y = boundary F y x := by
  unfold boundary
  congr 1
  exact Multiset.map_congr rfl fun sb _ => by rw [ordPairCount_comm]

lemma boundary_sum_list (L : List SignedFamily) (x y : ℕ) :
    boundary L.sum x y = (L.map (fun F => boundary F x y)).sum := by
  induction L with
  | nil => simp [boundary_zero]
  | cons F L ih => simp [boundary_add, ih]

lemma signedCount_add (F₁ F₂ : SignedFamily) (x : ℕ) :
    signedCount (F₁ + F₂) x = signedCount F₁ x + signedCount F₂ x := by
  simp [signedCount, Multiset.map_add, Multiset.sum_add]

lemma signedCard_add (F₁ F₂ : SignedFamily) :
    signedCard (F₁ + F₂) = signedCard F₁ + signedCard F₂ := by
  simp [signedCard, Multiset.map_add, Multiset.sum_add]

lemma signedCount_eq_sub (F : SignedFamily) (x : ℕ) :
    signedCount F x = (posCount F x : ℤ) - (negCount F x : ℤ) := by
  induction F using Multiset.induction_on with
  | empty => simp [signedCount, posCount, negCount]
  | cons sb F ih =>
    rcases sb with ⟨s, B⟩
    cases s <;> simp [signedCount, posCount, negCount, signVal] at ih ⊢ <;> omega

lemma posCount_add (F₁ F₂ : SignedFamily) (x : ℕ) :
    posCount (F₁ + F₂) x = posCount F₁ x + posCount F₂ x := by
  simp [posCount, Multiset.map_add, Multiset.sum_add]

lemma negCount_add (F₁ F₂ : SignedFamily) (x : ℕ) :
    negCount (F₁ + F₂) x = negCount F₁ x + negCount F₂ x := by
  simp [negCount, Multiset.map_add, Multiset.sum_add]

lemma mem_usedVerts_iff {F : SignedFamily} {x : ℕ} :
    x ∈ usedVerts F ↔ ∃ sb ∈ F, x ∈ sb.2 := by
  simp [usedVerts]

lemma usedVerts_mono {G F : SignedFamily} (h : G ≤ F) :
    usedVerts G ⊆ usedVerts F := by
  intro x hx
  rcases mem_usedVerts_iff.mp hx with ⟨sb, hsb, hxsb⟩
  exact mem_usedVerts_iff.mpr ⟨sb, Multiset.mem_of_le h hsb, hxsb⟩

lemma usedVerts_add (F₁ F₂ : SignedFamily) :
    usedVerts (F₁ + F₂) = usedVerts F₁ ∪ usedVerts F₂ := by
  ext x
  simp [mem_usedVerts_iff, or_and_right, exists_or]

lemma boundary_eq_zero_of_not_mem_usedVerts {F : SignedFamily} {x y : ℕ}
    (hx : x ∉ usedVerts F) : boundary F x y = 0 := by
  unfold boundary
  have h0 : F.map (fun sb => signVal sb.1 * ordPairCount sb.2 x y) = F.map (fun _ => (0 : ℤ)) := by
    refine Multiset.map_congr rfl fun sb hsb => ?_
    have hnot : x ∉ sb.2 := fun hmem => hx (mem_usedVerts_iff.mpr ⟨sb, hsb, hmem⟩)
    rw [ordPairCount_zero_of_not_mem hnot, mul_zero]
  rw [h0, Multiset.map_const', Multiset.sum_replicate, smul_zero]

lemma isUniform_of_le {q : ℕ} {G F : SignedFamily} (hF : IsUniform q F) (hGF : G ≤ F) :
    IsUniform q G :=
  fun sb hsb => hF sb (Multiset.mem_of_le hGF hsb)

lemma isUniform_add {q : ℕ} {F₁ F₂ : SignedFamily} :
    IsUniform q (F₁ + F₂) ↔ IsUniform q F₁ ∧ IsUniform q F₂ := by
  constructor
  · intro h
    exact ⟨fun sb hsb => h sb (Multiset.mem_add.mpr (Or.inl hsb)),
      fun sb hsb => h sb (Multiset.mem_add.mpr (Or.inr hsb))⟩
  · rintro ⟨h₁, h₂⟩ sb hsb
    rcases Multiset.mem_add.mp hsb with h | h
    · exact h₁ sb h
    · exact h₂ sb h

lemma isUniform_merge {q : ℕ} {F : SignedFamily} (a b : ℕ) (hF : IsUniform q F) :
    IsUniform q (mergeFamily a b F) := by
  intro sb hsb
  rcases Multiset.mem_map.mp hsb with ⟨sb₀, hsb₀, rfl⟩
  simpa using hF sb₀ hsb₀

lemma card_mergeFamily (a b : ℕ) (F : SignedFamily) :
    (mergeFamily a b F).card = F.card :=
  Multiset.card_map _ _

lemma usedVerts_mergeFamily (a b : ℕ) (F : SignedFamily) :
    usedVerts (mergeFamily a b F) = (usedVerts F).image (mergeFn a b) := by
  ext u
  simp only [mem_usedVerts_iff, mergeFamily, Multiset.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨sb, hsb, rfl⟩, hu⟩
    rcases Multiset.mem_map.mp hu with ⟨x, hxsb, rfl⟩
    exact ⟨x, ⟨sb, hsb, hxsb⟩, rfl⟩
  · rintro ⟨x, ⟨sb, hsb, hxsb⟩, rfl⟩
    exact ⟨(sb.1, sb.2.map (mergeFn a b)), ⟨sb, hsb, rfl⟩, Multiset.mem_map_of_mem _ hxsb⟩

/-- Sum of `B.count y` over any finset `S` containing `B.toFinset` equals `B.card`. -/
lemma sum_count_eq_card {B : Multiset ℕ} {S : Finset ℕ} (hS : B.toFinset ⊆ S) :
    ∑ y ∈ S, (B.count y : ℤ) = (B.card : ℤ) := by
  have h1 : ∑ y ∈ B.toFinset, B.count y = B.card := Multiset.toFinset_sum_count_eq B
  have h2 : ∑ y ∈ S, B.count y = ∑ y ∈ B.toFinset, B.count y := by
    symm
    refine Finset.sum_subset hS fun y _ hy => ?_
    exact Multiset.count_eq_zero.mpr (by simpa using hy)
  exact_mod_cast (h2.trans h1)

/-- Degree sum of `ordPairCount` for a single block `B`. -/
lemma sum_ordPairCount_eq {B : Multiset ℕ} {S : Finset ℕ} (hS : B.toFinset ⊆ S) (x : ℕ) :
    ∑ y ∈ S, ordPairCount B x y = ((B.card : ℤ) - 1) * (B.count x : ℤ) := by
  by_cases hx : x ∈ B
  · have hxS : x ∈ S := hS (Multiset.mem_toFinset.mpr hx)
    have hsplit : ∑ y ∈ S, ordPairCount B x y =
        (∑ y ∈ S, (B.count x : ℤ) * (B.count y : ℤ)) - (B.count x : ℤ) := by
      have hterm : ∀ y ∈ S, ordPairCount B x y =
          (B.count x : ℤ) * (B.count y : ℤ) - (if y = x then (B.count x : ℤ) else 0) := by
        intro y _
        unfold ordPairCount
        by_cases hxy : x = y
        · subst hxy; simp; ring
        · have hyx : y ≠ x := Ne.symm hxy
          simp [hxy, hyx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' S x]
      simp [hxS]
    rw [hsplit, ← Finset.mul_sum, sum_count_eq_card hS]
    ring
  · have hc : B.count x = 0 := Multiset.count_eq_zero.mpr hx
    have h0 : ∑ y ∈ S, ordPairCount B x y = 0 :=
      Finset.sum_eq_zero fun y _ => ordPairCount_zero_of_not_mem hx
    simp [h0, hc]

/-- Degree identity: summing `boundary F x y` over `y ∈ S` (with `usedVerts F ⊆ S`) equals
`(q - 1) * signedCount F x`. -/
lemma degree_identity {q : ℕ} {F : SignedFamily} {S : Finset ℕ}
    (hq : 1 ≤ q) (hF : IsUniform q F) (hS : usedVerts F ⊆ S) (x : ℕ) :
    ∑ y ∈ S, boundary F x y = ((q - 1 : ℕ) : ℤ) * signedCount F x := by
  induction F using Multiset.induction_on with
  | empty => simp [boundary_zero, signedCount]
  | cons sb F ih =>
    have hsb : sb.2.card = q := hF sb (Multiset.mem_cons_self _ _)
    have hF' : IsUniform q F := fun t ht => hF t (Multiset.mem_cons_of_mem ht)
    have hSsb : sb.2.toFinset ⊆ S := by
      intro z hz
      exact hS (mem_usedVerts_iff.mpr ⟨sb, Multiset.mem_cons_self _ _, Multiset.mem_toFinset.mp hz⟩)
    have hSF : usedVerts F ⊆ S :=
      (usedVerts_mono (Multiset.le_cons_self F sb)).trans hS
    have hcons : sb ::ₘ F = {sb} + F := by simp
    rw [hcons]
    simp only [boundary_add, signedCount_add, Finset.sum_add_distrib, boundary_singleton]
    rw [ih hF' hSF]
    have hsingle : ∑ y ∈ S, signVal sb.1 * ordPairCount sb.2 x y =
        ((q - 1 : ℕ) : ℤ) * (signVal sb.1 * (sb.2.count x : ℤ)) := by
      rw [← Finset.mul_sum, sum_ordPairCount_eq hSsb x, hsb]
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      rw [hq1]; ring
    rw [hsingle]
    simp [signedCount]
    ring

/-- Total mass identity: summing `boundary F x y` over `x, y ∈ S` equals `q * (q - 1) * signedCard F`. -/
lemma mass_identity {q : ℕ} {F : SignedFamily} {S : Finset ℕ}
    (hq : 1 ≤ q) (hF : IsUniform q F) (hS : usedVerts F ⊆ S) :
    ∑ x ∈ S, ∑ y ∈ S, boundary F x y = ((q * (q - 1) : ℕ) : ℤ) * signedCard F := by
  have hdeg : ∀ x ∈ S, ∑ y ∈ S, boundary F x y = ((q - 1 : ℕ) : ℤ) * signedCount F x :=
    fun x _ => degree_identity hq hF hS x
  rw [Finset.sum_congr rfl hdeg, ← Finset.mul_sum]
  have hsc : ∀ (G : SignedFamily), IsUniform q G → usedVerts G ⊆ S →
      ∑ x ∈ S, signedCount G x = (q : ℤ) * signedCard G := by
    intro G
    induction G using Multiset.induction_on with
    | empty => intro _ _; simp [signedCount, signedCard]
    | cons sb G ih =>
      intro hG hSG
      have hsb : sb.2.card = q := hG sb (Multiset.mem_cons_self _ _)
      have hG' : IsUniform q G := fun t ht => hG t (Multiset.mem_cons_of_mem ht)
      have hSsb : sb.2.toFinset ⊆ S := by
        intro z hz
        exact hSG (mem_usedVerts_iff.mpr ⟨sb, Multiset.mem_cons_self _ _, Multiset.mem_toFinset.mp hz⟩)
      have hSG' : usedVerts G ⊆ S :=
        (usedVerts_mono (Multiset.le_cons_self G sb)).trans hSG
      have hcons : sb ::ₘ G = {sb} + G := by simp
      rw [hcons]
      simp only [signedCount_add, signedCard_add, Finset.sum_add_distrib]
      rw [ih hG' hSG']
      have h1 : ∑ x ∈ S, signedCount {sb} x = (q : ℤ) * signVal sb.1 := by
        simp only [signedCount, Multiset.map_singleton, Multiset.sum_singleton]
        rw [← Finset.mul_sum, sum_count_eq_card hSsb, hsb, mul_comm]
      rw [h1]
      simp [signedCard]
      ring
  rw [hsc F hF hS]
  push_cast
  ring

/-- In any family with `BdrySupp F R` and `q ≥ 2`, every nonroot `x ∉ R` has `posCount F x = negCount F x`. -/
lemma nonroot_posCount_eq_negCount {q : ℕ} {F : SignedFamily} {R : Finset ℕ}
    (hq : 2 ≤ q) (hF : IsUniform q F) (hR : BdrySupp F R) {x : ℕ} (hx : x ∉ R) :
    posCount F x = negCount F x := by
  have h0 : ∑ y ∈ usedVerts F, boundary F x y = 0 :=
    Finset.sum_eq_zero fun y _ => hR x y (Or.inl hx)
  rw [degree_identity (by omega) hF Subset.rfl x] at h0
  have hq1 : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hsc : signedCount F x = 0 := (mul_eq_zero.mp h0).resolve_left hq1
  rw [signedCount_eq_sub] at hsc
  omega

/-- Every closed uniform family with `q ≥ 2` has `signedCard F = 0` and even cardinality. -/
lemma closed_balanced {q : ℕ} {F : SignedFamily} (hq : 2 ≤ q) (hF : IsUniform q F)
    (hclosed : IsClosed F) : signedCard F = 0 ∧ Even F.card := by
  have h0 : ∑ x ∈ usedVerts F, ∑ y ∈ usedVerts F, boundary F x y = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hclosed x y
  rw [mass_identity (by omega) hF Subset.rfl] at h0
  have hq0 : ((q * (q - 1) : ℕ) : ℤ) ≠ 0 := by
    have : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hsc : signedCard F = 0 := (mul_eq_zero.mp h0).resolve_left hq0
  have hcard : (F.card : ℤ) = 2 * ((F.filter (fun sb => sb.1)).card : ℤ) - signedCard F := by
    clear h0 hsc hclosed hF
    induction F using Multiset.induction_on with
    | empty => simp [signedCard]
    | cons sb F ih =>
      rcases sb with ⟨s, B⟩
      cases s <;> simp [signedCard, signVal] at ih ⊢ <;> omega
  have heven : Even F.card := by
    refine ⟨(F.filter (fun sb => sb.1)).card, ?_⟩
    omega
  exact ⟨hsc, heven⟩

/-- Identical opposite blocks form a 2-block closed family. -/
lemma isClosed_identical_pair (B : Multiset ℕ) :
    IsClosed ({(true, B), (false, B)} : SignedFamily) := by
  intro x y
  simp [boundary, signVal]

/-- If `F` has `HasNoClosedSub`, then `F` has no identical opposite blocks. -/
lemma no_identical_opp_of_noClosedSub {F : SignedFamily} (hF : HasNoClosedSub F) :
    ¬ HasIdenticalOpp F := by
  rintro ⟨B, hpos, hneg⟩
  have hpair : ({(true, B), (false, B)} : SignedFamily) ≤ F := by
    rw [Multiset.le_iff_count]
    intro sb
    by_cases h1 : sb = (true, B)
    · subst h1
      have hne : (true, B) ≠ (false, B) := by simp
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
        ↓reduceIte, ite_eq_right_iff.mpr (fun h => absurd h hne)]
      exact Multiset.count_pos.mpr hpos
    · by_cases h2 : sb = (false, B)
      · subst h2
        have hne : (false, B) ≠ (true, B) := by simp
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
          ↓reduceIte, ite_eq_right_iff.mpr (fun h => absurd h hne), add_zero]
        exact Multiset.count_pos.mpr hneg
      · simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
          ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_right_iff.mpr (fun h => absurd h h2)]
        exact Nat.zero_le _
  exact hF _ hpair (by simp) (isClosed_identical_pair B)

/-- If `F` is minimal closed with `F.card > 2`, then `F` has no identical opposite blocks. -/
lemma no_identical_opp_of_minimal {F : SignedFamily} (hF : IsMinimalClosed F) (hgt : 2 < F.card) :
    ¬ HasIdenticalOpp F := by
  rintro ⟨B, hpos, hneg⟩
  have hpair : ({(true, B), (false, B)} : SignedFamily) ≤ F := by
    rw [Multiset.le_iff_count]
    intro sb
    by_cases h1 : sb = (true, B)
    · subst h1
      have hne : (true, B) ≠ (false, B) := by simp
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
        ↓reduceIte, ite_eq_right_iff.mpr (fun h => absurd h hne)]
      exact Multiset.count_pos.mpr hpos
    · by_cases h2 : sb = (false, B)
      · subst h2
        have hne : (false, B) ≠ (true, B) := by simp
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
          ↓reduceIte, ite_eq_right_iff.mpr (fun h => absurd h hne), add_zero]
        exact Multiset.count_pos.mpr hneg
      · simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
          ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_right_iff.mpr (fun h => absurd h h2)]
        exact Nat.zero_le _
  have heq := hF.2.2 _ hpair (by simp) (isClosed_identical_pair B)
  rw [← heq] at hgt
  simp at hgt

/-- Two blocks with identical shadows are equal (when `q ≥ 2`). -/
lemma eq_of_ordPairCount_eq {q : ℕ} (hq : 2 ≤ q) {A B : Multiset ℕ}
    (hA : A.card = q) (hB : B.card = q) (heq : ∀ x y, ordPairCount A x y = ordPairCount B x y) :
    A = B := by
  ext x
  let S := A.toFinset ∪ B.toFinset
  have hSA : A.toFinset ⊆ S := Finset.subset_union_left
  have hSB : B.toFinset ⊆ S := Finset.subset_union_right
  have hsum : ∑ y ∈ S, ordPairCount A x y = ∑ y ∈ S, ordPairCount B x y :=
    Finset.sum_congr rfl fun y _ => heq x y
  rw [sum_ordPairCount_eq hSA x, sum_ordPairCount_eq hSB x, hA, hB] at hsum
  have hq1 : ((q : ℤ) - 1) ≠ 0 := by omega
  have hc : (A.count x : ℤ) = (B.count x : ℤ) := mul_left_cancel₀ hq1 hsum
  exact_mod_cast hc

/-- Exact ordered-pair boundary of a twin pair `+(W + {a}), -(W + {b})`. -/
lemma twin_ordPairCount_sub (W : Multiset ℕ) (a b x y : ℕ) :
    ordPairCount (W + {a}) x y - ordPairCount (W + {b}) x y =
      (W.count x : ℤ) * ((if y = a then 1 else 0) - (if y = b then 1 else 0)) +
      (W.count y : ℤ) * ((if x = a then 1 else 0) - (if x = b then 1 else 0)) := by
  unfold ordPairCount
  have hca : (W + {a}).count x = W.count x + if x = a then 1 else 0 := by
    simp [Multiset.count_add, Multiset.count_singleton]
  have hcb : (W + {b}).count x = W.count x + if x = b then 1 else 0 := by
    simp [Multiset.count_add, Multiset.count_singleton]
  have hcya : (W + {a}).count y = W.count y + if y = a then 1 else 0 := by
    simp [Multiset.count_add, Multiset.count_singleton]
  have hcyb : (W + {b}).count y = W.count y + if y = b then 1 else 0 := by
    simp [Multiset.count_add, Multiset.count_singleton]
  rw [hca, hcb, hcya, hcyb]
  by_cases hxy : x = y <;> by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    by_cases hya : y = a <;> by_cases hyb : y = b <;>
    simp_all <;> ring

lemma boundary_twinPairBlocks (W : Multiset ℕ) (a b x y : ℕ) :
    boundary (twinPairBlocks W a b) x y =
      (W.count x : ℤ) * ((if y = a then 1 else 0) - (if y = b then 1 else 0)) +
      (W.count y : ℤ) * ((if x = a then 1 else 0) - (if x = b then 1 else 0)) := by
  have h1 : boundary (twinPairBlocks W a b) x y =
      ordPairCount (W + {a}) x y - ordPairCount (W + {b}) x y := by
    simp [twinPairBlocks, boundary, signVal]
    ring
  rw [h1, twin_ordPairCount_sub]

/-- Linearity of `ordPairCount` under any vertex relabeling `f : ℕ → ℕ`. -/
lemma ordPairCount_map_eq (f : ℕ → ℕ) (B : Multiset ℕ) {S : Finset ℕ}
    (hS : B.toFinset ⊆ S) (u v : ℕ) :
    ordPairCount (B.map f) u v =
      ∑ x ∈ S.filter (fun x => f x = u), ∑ y ∈ S.filter (fun y => f y = v), ordPairCount B x y := by
  have hcount : ∀ w, ((B.map f).count w : ℤ) = ∑ x ∈ S.filter (fun x => f x = w), (B.count x : ℤ) := by
    intro w
    have hnat : (B.map f).count w = ∑ x ∈ S.filter (fun x => f x = w), B.count x := by
      clear u v
      induction B using Multiset.induction_on with
      | empty => simp
      | cons z B ih =>
        have hzS : z ∈ S := hS (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _))
        have hSB : B.toFinset ⊆ S := fun t ht => hS (Multiset.mem_toFinset.mpr
          (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp ht)))
        rw [Multiset.map_cons, Multiset.count_cons, ih hSB]
        by_cases hfz : f z = w
        · have hzF : z ∈ S.filter (fun x => f x = w) := Finset.mem_filter.mpr ⟨hzS, hfz⟩
          have hsum : ∑ x ∈ S.filter (fun x => f x = w), (z ::ₘ B).count x =
              (∑ x ∈ S.filter (fun x => f x = w), B.count x) + 1 := by
            have hterm : ∀ x ∈ S.filter (fun x => f x = w),
                (z ::ₘ B).count x = B.count x + if z = x then 1 else 0 := by
              intro x _; simp [Multiset.count_cons, eq_comm]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
            simp [hzF]
          simp [hfz, hsum]
        · have hzF : z ∉ S.filter (fun x => f x = w) := by simp [hfz]
          have hsum : ∑ x ∈ S.filter (fun x => f x = w), (z ::ₘ B).count x =
              ∑ x ∈ S.filter (fun x => f x = w), B.count x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hne : x ≠ z := fun h => hzF (h ▸ hx)
            simp [hne]
          simp [hsum, Ne.symm hfz]
    exact_mod_cast hnat
  unfold ordPairCount
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    rw [hcount u]
    have hsplit : ∀ x ∈ S.filter (fun x => f x = u),
        ∑ y ∈ S.filter (fun y => f y = u),
          (if x = y then (B.count x : ℤ) * ((B.count x : ℤ) - 1) else (B.count x : ℤ) * (B.count y : ℤ)) =
        (B.count x : ℤ) * (∑ y ∈ S.filter (fun y => f y = u), (B.count y : ℤ)) - (B.count x : ℤ) := by
      intro x hx
      have hterm : ∀ y ∈ S.filter (fun y => f y = u),
          (if x = y then (B.count x : ℤ) * ((B.count x : ℤ) - 1) else (B.count x : ℤ) * (B.count y : ℤ)) =
          (B.count x : ℤ) * (B.count y : ℤ) - (if y = x then (B.count x : ℤ) else 0) := by
        intro y _
        by_cases hxy : x = y
        · subst hxy; simp; ring
        · simp [hxy, Ne.symm hxy]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' _ x, ← Finset.mul_sum]
      simp [hx]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  · simp only [huv, ↓reduceIte]
    rw [hcount u, hcount v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hxy : x ≠ y := by
      intro h; subst h
      exact huv ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    simp [hxy]

/-- Linearity of `boundary` under vertex merging `mergeFamily a b F`. -/
lemma boundary_mergeFamily (a b : ℕ) (F : SignedFamily) {S : Finset ℕ}
    (hS : usedVerts F ⊆ S) (u v : ℕ) :
    boundary (mergeFamily a b F) u v =
      ∑ x ∈ S.filter (fun x => mergeFn a b x = u),
        ∑ y ∈ S.filter (fun y => mergeFn a b y = v), boundary F x y := by
  induction F using Multiset.induction_on with
  | empty => simp [mergeFamily, boundary_zero]
  | cons sb F ih =>
    have hSsb : sb.2.toFinset ⊆ S := fun z hz =>
      hS (mem_usedVerts_iff.mpr ⟨sb, Multiset.mem_cons_self _ _, Multiset.mem_toFinset.mp hz⟩)
    have hSF : usedVerts F ⊆ S := (usedVerts_mono (Multiset.le_cons_self F sb)).trans hS
    have hcons : sb ::ₘ F = {sb} + F := by simp
    rw [hcons]
    have hmap : mergeFamily a b ({sb} + F) = mergeFamily a b {sb} + mergeFamily a b F := by
      simp [mergeFamily]
    rw [hmap, boundary_add, ih hSF]
    simp only [boundary_add, Finset.sum_add_distrib]
    congr 1
    simp only [mergeFamily, Multiset.map_singleton, boundary_singleton]
    rw [ordPairCount_map_eq (mergeFn a b) sb.2 hSsb u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]

/-- Merging `b` into `a` preserves closedness. -/
lemma isClosed_mergeFamily {a b : ℕ} {F : SignedFamily} (hclosed : IsClosed F) :
    IsClosed (mergeFamily a b F) := by
  intro u v
  rw [boundary_mergeFamily a b F Subset.rfl u v]
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hclosed x y

/-- Merging `b` into `a` sends `BdrySupp F R` to `BdrySupp (mergeFamily a b F) (R.image (mergeFn a b))`. -/
lemma bdrySupp_mergeFamily {a b : ℕ} {F : SignedFamily} {R : Finset ℕ} (hR : BdrySupp F R) :
    BdrySupp (mergeFamily a b F) (R.image (mergeFn a b)) := by
  intro u v huv
  rw [boundary_mergeFamily a b F Subset.rfl u v]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  apply hR x y
  rcases huv with hu | hv
  · left
    intro hxR
    exact hu (Finset.mem_image.mpr ⟨x, hxR, (Finset.mem_filter.mp hx).2⟩)
  · right
    intro hyR
    exact hv (Finset.mem_image.mpr ⟨y, hyR, (Finset.mem_filter.mp hy).2⟩)

/-- Lifting a subfamily `H' ≤ mergeFamily a b F` to a preimage subfamily `H ≤ F` with `mergeFamily a b H = H'`. -/
lemma exists_preimage_subfamily (a b : ℕ) {F H' : SignedFamily} (h : H' ≤ mergeFamily a b F) :
    ∃ H : SignedFamily, H ≤ F ∧ mergeFamily a b H = H' := by
  induction F using Multiset.induction_on generalizing H' with
  | empty =>
    simp only [mergeFamily, Multiset.map_zero, Multiset.le_zero] at h
    exact ⟨0, Multiset.zero_le _, by simp [mergeFamily, h]⟩
  | cons sb F ih =>
    have hmap : mergeFamily a b (sb ::ₘ F) =
        (sb.1, sb.2.map (mergeFn a b)) ::ₘ mergeFamily a b F := by
      simp [mergeFamily]
    rw [hmap] at h
    by_cases hmem : (sb.1, sb.2.map (mergeFn a b)) ∈ H'
    · have hle : H'.erase (sb.1, sb.2.map (mergeFn a b)) ≤ mergeFamily a b F := by
        have h1 := Multiset.erase_le_erase (sb.1, sb.2.map (mergeFn a b)) h
        simpa using h1
      obtain ⟨H, hHF, hHmap⟩ := ih hle
      refine ⟨sb ::ₘ H, Multiset.cons_le_cons sb hHF, ?_⟩
      simp only [mergeFamily, Multiset.map_cons]
      change (sb.1, sb.2.map (mergeFn a b)) ::ₘ mergeFamily a b H = H'
      rw [hHmap, Multiset.cons_erase hmem]
    · have hle : H' ≤ mergeFamily a b F := by
        rw [Multiset.le_iff_count] at h ⊢
        intro x
        have hx := h x
        by_cases hxeq : x = (sb.1, sb.2.map (mergeFn a b))
        · subst hxeq
          have hc0 : H'.count (sb.1, sb.2.map (mergeFn a b)) = 0 :=
            Multiset.count_eq_zero.mpr hmem
          omega
        · simpa [Multiset.count_cons, hxeq] using hx
      obtain ⟨H, hHF, hHmap⟩ := ih hle
      exact ⟨H, hHF.trans (Multiset.le_cons_self F sb), hHmap⟩

/-- If `mergeFamily a b M` is closed and `boundary M x y = 0` whenever `x ∈ {a, b}` or `y ∈ {a, b}`,
then `M` itself is closed. -/
lemma isClosed_of_merge_closed_and_apices_zero {a b : ℕ} {M : SignedFamily}
    (hMc : IsClosed (mergeFamily a b M))
    (hab : ∀ x y, (x = a ∨ x = b ∨ y = a ∨ y = b) → boundary M x y = 0) :
    IsClosed M := by
  intro x y
  by_cases h : x = a ∨ x = b ∨ y = a ∨ y = b
  · exact hab x y h
  · push Not at h
    rcases h with ⟨hxa, hxb, hya, hyb⟩
    by_cases hxM : x ∈ usedVerts M
    · by_cases hyM : y ∈ usedVerts M
      · have h0 := hMc x y
        rw [boundary_mergeFamily a b M Subset.rfl x y] at h0
        have hfx : (usedVerts M).filter (fun z => mergeFn a b z = x) = {x} := by
          apply Finset.ext; intro z
          rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hfz⟩
            simp only [mergeFn] at hfz
            split_ifs at hfz with hzb
            · exact absurd hfz.symm hxa
            · exact hfz
          · rintro rfl
            exact ⟨hxM, by simp [mergeFn, hxb]⟩
        have hfy : (usedVerts M).filter (fun z => mergeFn a b z = y) = {y} := by
          apply Finset.ext; intro z
          rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hfz⟩
            simp only [mergeFn] at hfz
            split_ifs at hfz with hzb
            · exact absurd hfz.symm hya
            · exact hfz
          · rintro rfl
            exact ⟨hyM, by simp [mergeFn, hyb]⟩
        rw [hfx, hfy] at h0
        simpa using h0
      · rw [boundary_comm]
        exact boundary_eq_zero_of_not_mem_usedVerts hyM
    · exact boundary_eq_zero_of_not_mem_usedVerts hxM

/-- Every nonempty closed family admits a partition into a list of minimal closed subfamilies,
and if a specified minimal closed subfamily `P₀ ≤ F` is given, it can be placed first. -/
lemma exists_minimal_closed_partition (F : SignedFamily) (hF : IsClosed F) :
    ∃ L : List SignedFamily, L.sum = F ∧ ∀ P ∈ L, IsMinimalClosed P := by
  -- Strong induction on `F.card`
  suffices ∀ n (F : SignedFamily), F.card ≤ n → IsClosed F →
      ∃ L : List SignedFamily, L.sum = F ∧ ∀ P ∈ L, IsMinimalClosed P from
    this F.card F le_rfl hF
  intro n
  induction n with
  | zero =>
    intro F hcard _
    have h0 : F = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨[], by simp [h0], by simp⟩
  | succ n ih =>
    intro F hcard hFc
    by_cases h0 : F = 0
    · exact ⟨[], by simp [h0], by simp⟩
    · -- Pick a minimal-cardinality nonempty closed subfamily `P ≤ F`
      have hex : ∃ k, ∃ P : SignedFamily, P ≤ F ∧ P ≠ 0 ∧ IsClosed P ∧ P.card = k :=
        ⟨F.card, F, le_rfl, h0, hFc, rfl⟩
      classical
      let k₀ := Nat.find hex
      obtain ⟨P, hPF, hPne, hPc, hPcard⟩ := Nat.find_spec hex
      have hPmin : IsMinimalClosed P := by
        refine ⟨hPne, hPc, fun Q hQP hQne hQc => ?_⟩
        have hle : k₀ ≤ Q.card := Nat.find_min' hex ⟨Q, hQP.trans hPF, hQne, hQc, rfl⟩
        have hge : Q.card ≤ P.card := Multiset.card_le_card hQP
        exact Multiset.eq_of_le_of_card_le hQP (by omega)
      have hrem_closed : IsClosed (F - P) := by
        intro x y
        have hadd := boundary_add (F - P) P x y
        rw [tsub_add_cancel_of_le hPF, hFc x y, hPc x y, add_zero] at hadd
        exact hadd.symm
      have hPpos : 0 < P.card := Multiset.card_pos.mpr hPne
      have hrem_card : (F - P).card ≤ n := by
        have := Multiset.card_sub hPF
        omega
      obtain ⟨L, hLsum, hLmin⟩ := ih (F - P) hrem_card hrem_closed
      refine ⟨P :: L, ?_, ?_⟩
      · rw [List.sum_cons, hLsum, add_tsub_cancel_of_le hPF]
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQL
        · exact hPmin
        · exact hLmin Q hQL

/-- Existence of an inclusion-maximal closed subfamily `M' ≤ F'` containing a given closed subfamily `P₀ ≤ F'`. -/
lemma exists_max_closed_subfamily_containing {F' P₀ : SignedFamily}
    (hP₀le : P₀ ≤ F') (hP₀c : IsClosed P₀) :
    ∃ M' : SignedFamily, P₀ ≤ M' ∧ M' ≤ F' ∧ IsClosed M' ∧
      HasNoClosedSub (F' - M') := by
  classical
  have hex : ∃ k, ∃ M' : SignedFamily, P₀ ≤ M' ∧ M' ≤ F' ∧ IsClosed M' ∧ (F' - M').card = k :=
    ⟨(F' - P₀).card, P₀, le_rfl, hP₀le, hP₀c, rfl⟩
  obtain ⟨M', hP₀M', hM'F', hM'c, hmin⟩ := Nat.find_spec hex
  refine ⟨M', hP₀M', hM'F', hM'c, ?_⟩
  intro G hGle hGne hGc
  have hMGle : M' + G ≤ F' := by
    have := add_le_add_left hGle M'
    rwa [tsub_add_cancel_of_le hM'F', add_comm] at this
  have hMGc : IsClosed (M' + G) := fun x y => by rw [boundary_add, hM'c x y, hGc x y, add_zero]
  have hbound : Nat.find hex ≤ (F' - (M' + G)).card :=
    Nat.find_min' hex ⟨M' + G, hP₀M'.trans (Multiset.le_add_right _ _), hMGle, hMGc, rfl⟩
  have hGpos : 0 < G.card := Multiset.card_pos.mpr hGne
  have hcard1 : (F' - M').card = F'.card - M'.card := Multiset.card_sub hM'F'
  have hcard2 : (F' - (M' + G)).card = F'.card - (M'.card + G.card) := by
    rw [Multiset.card_sub hMGle, Multiset.card_add]
  have hleF : M'.card + G.card ≤ F'.card := by
    simpa [Multiset.card_add] using Multiset.card_le_card hMGle
  omega

/-! ### Section 2: Twin-Merge Induction Steps (§2.1 Open and §2.2 Closed) -/

/-- Section 2.1 (Open twin-merge step):
Suppose `F` is open (uniform of size `q ≥ 4`, nonempty, no closed subfamily, `BdrySupp F R`),
and `F` has a twin pair `+(W + {a}), -(W + {b})` (`a ≠ b`) with at least one apex outside `R`.
If the open bound `O` holds for all strictly smaller uniform families, then `O` holds for `F`. -/
theorem open_twin_merge_step {q : ℕ} (hq : 4 ≤ q)
    {F : SignedFamily} {R : Finset ℕ}
    (hF : IsUniform q F) (hFne : F ≠ 0) (hNoCl : HasNoClosedSub F) (hBdry : BdrySupp F R)
    {W : Multiset ℕ} {a b : ℕ} (htwin : HasTwinWith F W a b)
    (hap : a ∉ R ∨ b ∉ R)
    (ihO : ∀ (G : SignedFamily) (RG : Finset ℕ),
      G.card < F.card → IsUniform q G → G ≠ 0 → HasNoClosedSub G → BdrySupp G RG →
      4 * (usedVerts G \ RG).card + eta2 q G.card ≤ (q - 1) * G.card) :
    4 * (usedVerts F \ R).card + eta2 q F.card ≤ (q - 1) * F.card := by
  classical
  rcases htwin with ⟨hab, hpos, hneg⟩
  -- Build the twin pair subfamily `P₀ ≤ F`
  have hP₀le : twinPairBlocks W a b ≤ F := by
    rw [Multiset.le_iff_count]
    intro sb
    by_cases h1 : sb = (true, W + {a})
    · subst h1
      have hne : (true, W + {a}) ≠ (false, W + {b}) := by simp
      simp [twinPairBlocks, hne]
      exact Multiset.count_pos.mpr hpos
    · by_cases h2 : sb = (false, W + {b})
      · subst h2
        have hne : (false, W + {b}) ≠ (true, W + {a}) := by simp
        simp [twinPairBlocks, hne]
        exact Multiset.count_pos.mpr hneg
      · simp [twinPairBlocks, h1, h2]
  -- Project by merging `b` into `a`
  let F' := mergeFamily a b F
  let R' := R.image (mergeFn a b)
  let P₀' := mergeFamily a b (twinPairBlocks W a b)
  have hP₀'le : P₀' ≤ F' := Multiset.map_le_map hP₀le
  have hP₀'eq : P₀' = {(true, (W + {a}).map (mergeFn a b)), (false, (W + {a}).map (mergeFn a b))} := by
    have hmap_ab : (W + {b}).map (mergeFn a b) = (W + {a}).map (mergeFn a b) := by
      simp [Multiset.map_add, mergeFn]
    simp [P₀', mergeFamily, twinPairBlocks, hmap_ab]
  have hP₀'c : IsClosed P₀' := by
    rw [hP₀'eq]; exact isClosed_identical_pair _
  -- Check that `F'` is not closed (injectivity of `mergeFn a b` on `R`)
  have hInjR : Set.InjOn (mergeFn a b) (R : Set ℕ) := by
    intro x hx y hy hxy
    simp only [mergeFn] at hxy
    by_cases hxb : x = b <;> by_cases hyb : y = b
    · exact hxb.trans hyb.symm
    · simp only [hxb, hyb, ↓reduceIte] at hxy
      rcases hap with haR | hbR
      · exact absurd (hxy ▸ hy) haR
      · exact absurd (hxb ▸ hx) hbR
    · simp only [hxb, hyb, ↓reduceIte] at hxy
      rcases hap with haR | hbR
      · exact absurd (hxy.symm ▸ hx) haR
      · exact absurd (hyb ▸ hy) hbR
    · simpa [hxb, hyb] using hxy
  have hF'notc : ¬ IsClosed F' := by
    intro hF'c
    apply hNoCl F le_rfl hFne
    intro x y
    by_cases hxyR : x ∈ R ∧ y ∈ R
    · rcases hxyR with ⟨hxR, hyR⟩
      have h0 := hF'c (mergeFn a b x) (mergeFn a b y)
      rw [boundary_mergeFamily a b F (Finset.subset_union_left (s₂ := R)) _ _] at h0
      have hfilt : ∀ z ∈ R, ∀ w ∈ (usedVerts F ∪ R).filter (fun t => mergeFn a b t = mergeFn a b z),
          w ∈ R → w = z := fun z hz w hw hwR => hInjR hwR hz (Finset.mem_filter.mp hw).2
      have hsum_eq : ∑ u ∈ (usedVerts F ∪ R).filter (fun t => mergeFn a b t = mergeFn a b x),
          ∑ v ∈ (usedVerts F ∪ R).filter (fun t => mergeFn a b t = mergeFn a b y), boundary F u v =
          boundary F x y := by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · intro v hv hvy
            by_cases hvR : v ∈ R
            · exact absurd (hfilt y hyR v hv hvR) hvy
            · exact hBdry x v (Or.inr hvR)
          · intro hy_not
            have hy_in : y ∈ (usedVerts F ∪ R).filter (fun t => mergeFn a b t = mergeFn a b y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_union_right (usedVerts F) hyR, rfl⟩
            exact absurd hy_in hy_not
        · intro u hu hux
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases huR : u ∈ R
          · exact absurd (hfilt x hxR u hu huR) hux
          · exact hBdry u v (Or.inl huR)
        · intro hx_not
          have hx_in : x ∈ (usedVerts F ∪ R).filter (fun t => mergeFn a b t = mergeFn a b x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_union_right (usedVerts F) hxR, rfl⟩
          exact absurd hx_in hx_not
      rw [hsum_eq] at h0
      exact h0
    · rw [not_and_or] at hxyR
      exact hBdry x y hxyR
  -- Pick inclusion-maximal closed subfamily `M' ≤ F'` containing `P₀'`
  obtain ⟨M', hP₀'M', hM'F', hM'c, hN'noCl⟩ := exists_max_closed_subfamily_containing hP₀'le hP₀'c
  obtain ⟨M, hMF, hMmap⟩ := exists_preimage_subfamily a b hM'F'
  let N := F - M
  let N' := F' - M'
  have hMN : M + N = F := add_tsub_cancel_of_le hMF
  have hNmap : mergeFamily a b N = N' := by
    have h1 : mergeFamily a b M + mergeFamily a b N = F' := by
      show mergeFamily a b M + mergeFamily a b N = mergeFamily a b F
      rw [← hMN]; simp [mergeFamily]
    rw [hMmap] at h1
    have h2 : M' + N' = F' := add_tsub_cancel_of_le hM'F'
    exact add_left_cancel (h1.trans h2.symm)
  have hMcard_ge2 : 2 ≤ M.card := by
    have h1 : P₀'.card ≤ M'.card := Multiset.card_le_card hP₀'M'
    have hM'c : M'.card = M.card := by rw [← hMmap, card_mergeFamily]
    have h2 : P₀'.card = 2 := by rw [hP₀'eq]; simp
    omega
  have hN'ne : N' ≠ 0 := by
    intro hN0
    have hM'eq : M' = F' := by
      have := add_tsub_cancel_of_le hM'F'
      simpa [N', hN0] using this
    exact hF'notc (hM'eq ▸ hM'c)
  have hNne : N ≠ 0 := by
    intro h0; apply hN'ne; rw [← hNmap, h0]; simp [mergeFamily]
  have hMne : M ≠ 0 := Multiset.card_pos.mp (by omega)
  have hMlt : M.card < F.card := by
    have : M.card + N.card = F.card := by rw [← Multiset.card_add, hMN]
    have : 0 < N.card := Multiset.card_pos.mpr hNne
    omega
  have hN'lt : N'.card < F.card := by
    have : M.card + N'.card = F.card := by
      rw [← hNmap, card_mergeFamily, ← Multiset.card_add, hMN]
    omega
  have hM_unif : IsUniform q M := isUniform_of_le hF hMF
  have hN_unif : IsUniform q N := isUniform_of_le hF (Multiset.sub_le_self F M)
  have hN'_unif : IsUniform q N' := hNmap ▸ isUniform_merge a b hN_unif
  have hM'_unif : IsUniform q M' := hMmap ▸ isUniform_merge a b hM_unif
  -- Parity of `M` is even (since `M'` is closed)
  have hMeven : Even M.card := by
    have h := (closed_balanced (by omega) hM'_unif hM'c).2
    rwa [← hMmap, card_mergeFamily] at h
  -- Roots for `M`: `R_M = R ∪ {a, b} ∪ usedVerts N`
  let R_M : Finset ℕ := R ∪ {a, b} ∪ usedVerts N
  have hMBdry : BdrySupp M R_M := by
    have haux : ∀ x y, x ∉ R_M → boundary M x y = 0 := by
      intro x y hxRM
      have hxR : x ∉ R := fun h => hxRM (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hxN : x ∉ usedVerts N := fun h => hxRM (Finset.mem_union_right _ h)
      have hF0 : boundary F x y = 0 := hBdry x y (Or.inl hxR)
      have hN0 : boundary N x y = 0 := boundary_eq_zero_of_not_mem_usedVerts hxN
      rw [← hMN, boundary_add, hN0, add_zero] at hF0
      exact hF0
    intro x y hxy
    rcases hxy with hx | hy
    · exact haux x y hx
    · rw [boundary_comm]; exact haux y x hy
  have hMnoCl : HasNoClosedSub M := fun G hGM hGne hGc => hNoCl G (hGM.trans hMF) hGne hGc
  -- Boundary support for `N'` on `R'`
  have hN'Bdry : BdrySupp N' R' := by
    have hF'Bdry : BdrySupp F' R' := bdrySupp_mergeFamily hBdry
    intro u v huv
    have hF'0 := hF'Bdry u v huv
    have hsum : M' + N' = F' := add_tsub_cancel_of_le hM'F'
    rw [← hsum, boundary_add, hM'c u v, zero_add] at hF'0
    exact hF'0
  -- Apply induction hypothesis to `M` and `N'`
  have hIH_M := ihO M R_M hMlt hM_unif hMne hMnoCl hMBdry
  have hIH_N' := ihO N' R' hN'lt hN'_unif hN'ne hN'noCl hN'Bdry
  -- Verify `eta2 q M.card = 4` and `eta2 q N'.card = eta2 q F.card`
  have hetaM : eta2 q M.card = 4 := by
    unfold eta2
    split_ifs with h
    · exact absurd hMeven (Nat.not_even_iff_odd.mpr h.2)
    · rfl
  have hetaN' : eta2 q N'.card = eta2 q F.card := by
    have hsum : M.card + N'.card = F.card := by
      rw [← hNmap, card_mergeFamily, ← Multiset.card_add, hMN]
    rcases hMeven with ⟨k, hk⟩
    have hpar : Odd N'.card ↔ Odd F.card := by
      constructor
      · rintro ⟨m, hm⟩; exact ⟨k + m, by omega⟩
      · rintro ⟨m, hm⟩; exact ⟨m - k, by omega⟩
    simp only [eta2, hpar]
  -- Prove vertex inequality (1): `u ≤ u_M + u_N + 1`
  have hu_le : (usedVerts F \ R).card ≤ (usedVerts M \ R_M).card + (usedVerts N' \ R').card + 1 := by
    -- Split `usedVerts F \ R` into `(usedVerts M \ R_M)` and the rest `Rest`
    have hsub_M : usedVerts M \ R_M ⊆ usedVerts F \ R := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨usedVerts_mono hMF hx.1, fun hxR => hx.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hxR))⟩
    -- Define `Rest := (usedVerts F \ R) \ (usedVerts M \ R_M)`
    -- We show `Rest.card ≤ (usedVerts N' \ R').card + 1`
    have hcard_split : (usedVerts F \ R).card =
        (usedVerts M \ R_M).card + ((usedVerts F \ R) \ (usedVerts M \ R_M)).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub_M
      omega
    rw [hcard_split]
    suffices hrest : ((usedVerts F \ R) \ (usedVerts M \ R_M)).card ≤ (usedVerts N' \ R').card + 1 by
      omega
    -- Every `x ∈ Rest` either lies in `{a, b}` or in `usedVerts N \ (R ∪ {a, b})`
    let Rest := (usedVerts F \ R) \ (usedVerts M \ R_M)
    let RestOther := Rest \ ({a, b} : Finset ℕ)
    have hRest_sub : Rest ⊆ RestOther ∪ (Rest ∩ {a, b}) := by
      intro x hx
      by_cases habx : x ∈ ({a, b} : Finset ℕ)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, habx⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, habx⟩)
    have hRO_to_N' : RestOther ⊆ usedVerts N' \ R' := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases hx with ⟨hxRest, hxab⟩
      rw [Finset.mem_sdiff] at hxRest
      rcases hxRest with ⟨hxFR, hxnotMRM⟩
      rw [Finset.mem_sdiff] at hxFR
      rcases hxFR with ⟨hxF, hxR⟩
      have hxa : x ≠ a := fun h => hxab (by simp [h])
      have hxb : x ≠ b := fun h => hxab (by simp [h])
      have hxN : x ∈ usedVerts N := by
        rw [← hMN, usedVerts_add, Finset.mem_union] at hxF
        rcases hxF with hxM | hxN
        · by_contra hxnotN
          apply hxnotMRM
          rw [Finset.mem_sdiff]
          refine ⟨hxM, ?_⟩
          simp [R_M, hxR, hxa, hxb, hxnotN]
        · exact hxN
      rw [Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · rw [← hNmap, usedVerts_mergeFamily]
        exact Finset.mem_image.mpr ⟨x, hxN, by simp [mergeFn, hxb]⟩
      · intro hxR'
        rcases Finset.mem_image.mp hxR' with ⟨y, hyR, hyx⟩
        simp only [mergeFn] at hyx
        split_ifs at hyx with hyb
        · exact hxa hyx.symm
        · subst hyx; exact hxR hyR
    -- Now case split on whether both `a, b ∉ R` or only one is outside `R`
    by_cases hboth : a ∉ R ∧ b ∉ R
    · -- Both apices are nonroots: `a ∉ R'`, and at least one of `a, b` occurs in `usedVerts N`
      have ha_not_R' : a ∉ R' := by
        intro haR'
        rcases Finset.mem_image.mp haR' with ⟨y, hyR, hya⟩
        simp only [mergeFn] at hya
        split_ifs at hya with hyb
        · exact hboth.2 (hyb ▸ hyR)
        · exact hboth.1 (hya ▸ hyR)
      have hab_in_N : a ∈ usedVerts N ∨ b ∈ usedVerts N := by
        by_contra hneither
        push Not at hneither
        -- Then `M` would be closed!
        apply hMnoCl M le_rfl hMne
        apply isClosed_of_merge_closed_and_apices_zero (hMmap ▸ hM'c)
        intro x y hxy
        have haux : ∀ z w, (z = a ∨ z = b) → boundary M z w = 0 := by
          intro z w hz
          have hzR : z ∉ R := hz.elim (fun h => h ▸ hboth.1) (fun h => h ▸ hboth.2)
          have hzN : z ∉ usedVerts N := hz.elim (fun h => h ▸ hneither.1) (fun h => h ▸ hneither.2)
          have hF0 : boundary F z w = 0 := hBdry z w (Or.inl hzR)
          have hN0 : boundary N z w = 0 := boundary_eq_zero_of_not_mem_usedVerts hzN
          rw [← hMN, boundary_add, hN0, add_zero] at hF0
          exact hF0
        rcases hxy with hx | hx | hy | hy
        · exact hx ▸ haux a y (Or.inl rfl)
        · exact hx ▸ haux b y (Or.inr rfl)
        · rw [boundary_comm]; exact hy ▸ haux a x (Or.inl rfl)
        · rw [boundary_comm]; exact hy ▸ haux b x (Or.inr rfl)
      have ha_in_N' : a ∈ usedVerts N' \ R' := by
        rw [Finset.mem_sdiff]
        refine ⟨?_, ha_not_R'⟩
        rw [← hNmap, usedVerts_mergeFamily]
        rcases hab_in_N with haN | hbN
        · exact Finset.mem_image.mpr ⟨a, haN, by simp [mergeFn, hab]⟩
        · exact Finset.mem_image.mpr ⟨b, hbN, by simp [mergeFn]⟩
      have ha_not_RO : a ∉ RestOther := by simp [RestOther]
      have hcard_RO : RestOther.card + 1 ≤ (usedVerts N' \ R').card := by
        have hsub : insert a RestOther ⊆ usedVerts N' \ R' :=
          Finset.insert_subset_iff.mpr ⟨ha_in_N', hRO_to_N'⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem ha_not_RO] at hc
      have hcard_ab : (Rest ∩ {a, b}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_le_two)
      calc Rest.card ≤ (RestOther ∪ (Rest ∩ {a, b})).card := Finset.card_le_card hRest_sub
        _ ≤ RestOther.card + (Rest ∩ {a, b}).card := Finset.card_union_le _ _
        _ ≤ (usedVerts N' \ R').card + 1 := by omega
    · -- Exactly one apex is outside `R`, so `(Rest ∩ {a, b}).card ≤ 1`
      have hcard_ab : (Rest ∩ {a, b}).card ≤ 1 := by
        rw [not_and_or] at hboth
        push Not at hboth
        rcases hboth with haR | hbR
        · have hsub : Rest ∩ {a, b} ⊆ {b} := by
            intro x hx
            rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx.2 with hxa | hxb
            · exact absurd (hxa ▸ haR) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx.1).1).2
            · exact Finset.mem_singleton.mpr hxb
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : Rest ∩ {a, b} ⊆ {a} := by
            intro x hx
            rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx.2 with hxa | hxb
            · exact Finset.mem_singleton.mpr hxa
            · exact absurd (hxb ▸ hbR) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx.1).1).2
          exact (Finset.card_le_card hsub).trans (by simp)
      have hcard_RO : RestOther.card ≤ (usedVerts N' \ R').card := Finset.card_le_card hRO_to_N'
      calc Rest.card ≤ (RestOther ∪ (Rest ∩ {a, b})).card := Finset.card_le_card hRest_sub
        _ ≤ RestOther.card + (Rest ∩ {a, b}).card := Finset.card_union_le _ _
        _ ≤ (usedVerts N' \ R').card + 1 := by omega
  -- Combine `hIH_M` and `hIH_N'`
  have hFcard : M.card + N'.card = F.card := by
    rw [← hNmap, card_mergeFamily, ← Multiset.card_add, hMN]
  rw [hetaM] at hIH_M
  rw [hetaN'] at hIH_N'
  calc 4 * (usedVerts F \ R).card + eta2 q F.card
      ≤ 4 * ((usedVerts M \ R_M).card + (usedVerts N' \ R').card + 1) + eta2 q F.card := by omega
    _ = (4 * (usedVerts M \ R_M).card + 4) + (4 * (usedVerts N' \ R').card + eta2 q F.card) := by ring
    _ ≤ (q - 1) * M.card + (q - 1) * N'.card := by omega
    _ = (q - 1) * (M.card + N'.card) := by ring
    _ = (q - 1) * F.card := by rw [hFcard]

/-- Section 2.2 (Closed twin-merge step):
Suppose `F` is a minimal closed uniform family (`q ≥ 4`, `F.card > 2`) containing a twin pair.
If `(C)` and `(O)` hold for all strictly smaller uniform families, then `(C)` holds for `F`. -/
theorem closed_twin_merge_step {q : ℕ} (hq : 4 ≤ q)
    {F : SignedFamily}
    (hF : IsUniform q F) (hFmin : IsMinimalClosed F) (hFgt2 : 2 < F.card)
    {W : Multiset ℕ} {a b : ℕ} (htwin : HasTwinWith F W a b)
    (ihC : ∀ G : SignedFamily, G.card < F.card → IsUniform q G →
      IsMinimalClosed G → 2 < G.card → 4 * (usedVerts G).card ≤ (q - 1) * G.card + 8)
    (ihO : ∀ (G : SignedFamily) (RG : Finset ℕ), G.card < F.card → IsUniform q G →
      G ≠ 0 → HasNoClosedSub G → BdrySupp G RG →
      4 * (usedVerts G \ RG).card + eta2 q G.card ≤ (q - 1) * G.card) :
    4 * (usedVerts F).card ≤ (q - 1) * F.card + 8 := by
  classical
  rcases htwin with ⟨hab, hpos, hneg⟩
  -- Build the twin pair subfamily `P₀ ≤ F`
  have hP₀le : twinPairBlocks W a b ≤ F := by
    rw [Multiset.le_iff_count]
    intro sb
    by_cases h1 : sb = (true, W + {a})
    · subst h1
      have hne : (true, W + {a}) ≠ (false, W + {b}) := by simp
      simp [twinPairBlocks, hne]
      exact Multiset.count_pos.mpr hpos
    · by_cases h2 : sb = (false, W + {b})
      · subst h2
        have hne : (false, W + {b}) ≠ (true, W + {a}) := by simp
        simp [twinPairBlocks, hne]
        exact Multiset.count_pos.mpr hneg
      · simp [twinPairBlocks, h1, h2]
  let F' := mergeFamily a b F
  let P₀' := mergeFamily a b (twinPairBlocks W a b)
  have hP₀'le : P₀' ≤ F' := Multiset.map_le_map hP₀le
  have hP₀'eq : P₀' = {(true, (W + {a}).map (mergeFn a b)), (false, (W + {a}).map (mergeFn a b))} := by
    have hmap_ab : (W + {b}).map (mergeFn a b) = (W + {a}).map (mergeFn a b) := by
      simp [Multiset.map_add, mergeFn]
    simp [P₀', mergeFamily, twinPairBlocks, hmap_ab]
  have hP₀'c : IsClosed P₀' := by rw [hP₀'eq]; exact isClosed_identical_pair _
  have hF'c : IsClosed F' := isClosed_mergeFamily hFmin.2.1
  have hrem_c : IsClosed (F' - P₀') := by
    intro x y
    have h1 := boundary_add (F' - P₀') P₀' x y
    rw [tsub_add_cancel_of_le hP₀'le, hF'c x y, hP₀'c x y, add_zero] at h1
    exact h1.symm
  -- Partition `F' - P₀'` into minimal closed subfamilies, then prepend `P₀'`
  obtain ⟨L_rest, hL_rest_sum, hL_rest_min⟩ := exists_minimal_closed_partition (F' - P₀') hrem_c
  have hP₀'min : IsMinimalClosed P₀' := by
    refine ⟨by rw [hP₀'eq]; simp, hP₀'c, fun G hG hGne hGc => ?_⟩
    have hGu : IsUniform q G := isUniform_of_le (isUniform_merge a b (isUniform_of_le hF hP₀le)) hG
    have hev := (closed_balanced (by omega) hGu hGc).2
    have hGpos : 0 < G.card := Multiset.card_pos.mpr hGne
    have hGle2 : G.card ≤ 2 := by
      have := Multiset.card_le_card hG
      rwa [hP₀'eq] at this
    have hG2 : G.card = 2 := by
      rcases hev with ⟨k, hk⟩; omega
    exact Multiset.eq_of_le_of_card_le hG (by rw [hP₀'eq]; simp [hG2])
  let L' : List SignedFamily := P₀' :: L_rest
  have hL'_sum : L'.sum = F' := by
    rw [List.sum_cons, hL_rest_sum, add_tsub_cancel_of_le hP₀'le]
  have hL'_min : ∀ P ∈ L', IsMinimalClosed P := by
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hPr
    · exact hP₀'min
    · exact hL_rest_min P hPr
  have hL'_len_ge2 : 2 ≤ L'.length := by
    have hne : L_rest ≠ [] := by
      intro hnil
      rw [hnil] at hL_rest_sum
      have hcard : F'.card = P₀'.card := by
        rw [← hL'_sum]; simp [L', hnil]
      rw [card_mergeFamily] at hcard
      have h2 : P₀'.card = 2 := by rw [hP₀'eq]; simp
      omega
    cases L_rest with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [L']
  -- Lift the list partition `L'` of `F' = mergeFamily a b F` to a list partition `L` of `F`
  have hLift : ∀ (A : SignedFamily) (parts' : List SignedFamily),
      parts'.sum = mergeFamily a b A →
      ∃ parts : List SignedFamily, parts.sum = A ∧ parts.map (mergeFamily a b) = parts' := by
    intro A parts'
    induction parts' generalizing A with
    | nil =>
      intro hsum
      have h0 : A = 0 := by
        have hcard : A.card = 0 := by
          rw [← card_mergeFamily a b A, ← hsum]; simp
        exact Multiset.card_eq_zero.mp hcard
      exact ⟨[], by simp [h0], rfl⟩
    | cons Q' rest' ih =>
      intro hsum
      have hQ'le : Q' ≤ mergeFamily a b A := by
        rw [← hsum, List.sum_cons]; exact Multiset.le_add_right _ _
      obtain ⟨Q, hQA, hQmap⟩ := exists_preimage_subfamily a b hQ'le
      have hrest_sum : rest'.sum = mergeFamily a b (A - Q) := by
        have h1 : mergeFamily a b Q + mergeFamily a b (A - Q) = mergeFamily a b A := by
          unfold mergeFamily
          rw [← Multiset.map_add, add_tsub_cancel_of_le hQA]
        rw [← hsum, List.sum_cons, hQmap] at h1
        exact (add_left_cancel h1).symm
      obtain ⟨rest, hrest_sumA, hrest_map⟩ := ih (A - Q) hrest_sum
      exact ⟨Q :: rest, by simp [hrest_sumA, add_tsub_cancel_of_le hQA],
        by simp [hQmap, hrest_map]⟩
  obtain ⟨L, hL_sum, hL_map⟩ := hLift F L' hL'_sum
  have hL_len : L.length = L'.length := by rw [← hL_map, List.length_map]
  -- Properties of each part `Fi = L[i]`
  let n := L.length
  have hn2 : 2 ≤ n := by omega
  have hpart_le : ∀ i : Fin n, L[i] ≤ F := by
    intro i
    have hmem : L[i] ∈ L := List.getElem_mem i.2
    rw [← hL_sum]
    exact List.le_sum_of_mem hmem
  have hpart_min' : ∀ i : Fin n, IsMinimalClosed (mergeFamily a b L[i]) := by
    intro i
    have hmem : mergeFamily a b L[i] ∈ L' := by
      rw [← hL_map]
      exact List.mem_map_of_mem (List.getElem_mem i.2)
    exact hL'_min _ hmem
  have hpart_ne : ∀ i : Fin n, L[i] ≠ 0 := by
    intro i h0
    have hne := (hpart_min' i).1
    rw [h0] at hne
    simp [mergeFamily] at hne
  have hpart_lt : ∀ i : Fin n, L[i].card < F.card := by
    intro i
    have hi_lt : i.1 < n := i.2
    have hj_ex : ∃ j : Fin n, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
    obtain ⟨j, hji⟩ := hj_ex
    have hsplit : ∑ k : Fin n, L[k].card = F.card := by
      rw [← hL_sum, card_list_sum]
    have hjpos : 0 < L[j].card := Multiset.card_pos.mpr (hpart_ne j)
    have hle : L[i].card + L[j].card ≤ ∑ k : Fin n, L[k].card := by
      have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle2 := Finset.sum_le_sum_of_subset hpair_sub (f := fun k : Fin n => L[k].card)
      rwa [Finset.sum_pair hji.symm] at hle2
    omega
  have hpart_noCl : ∀ i : Fin n, HasNoClosedSub L[i] := by
    intro i G hG hGne hGc
    have heq := hFmin.2.2 G (hG.trans (hpart_le i)) hGne hGc
    have hlt := hpart_lt i
    have hle := Multiset.card_le_card hG
    rw [heq] at hle
    omega
  -- Every projected part uses `a` (since otherwise it would already be closed before merging)
  have hpart_uses_a : ∀ i : Fin n, a ∈ usedVerts (mergeFamily a b L[i]) := by
    intro i
    by_contra ha_not
    apply hpart_noCl i L[i] le_rfl (hpart_ne i)
    apply isClosed_of_merge_closed_and_apices_zero (hpart_min' i).2.1
    have ha_not_L : a ∉ usedVerts L[i] := fun h =>
      ha_not (by rw [usedVerts_mergeFamily]; exact Finset.mem_image.mpr ⟨a, h, by simp [mergeFn, hab]⟩)
    have hb_not_L : b ∉ usedVerts L[i] := fun h =>
      ha_not (by rw [usedVerts_mergeFamily]; exact Finset.mem_image.mpr ⟨b, h, by simp [mergeFn]⟩)
    intro x y hxy
    rcases hxy with rfl | rfl | rfl | rfl
    · exact boundary_eq_zero_of_not_mem_usedVerts ha_not_L
    · exact boundary_eq_zero_of_not_mem_usedVerts hb_not_L
    · rw [boundary_comm]; exact boundary_eq_zero_of_not_mem_usedVerts ha_not_L
    · rw [boundary_comm]; exact boundary_eq_zero_of_not_mem_usedVerts hb_not_L
  -- Define shared symbols among `V(F) \ {a, b}`: occurring in at least 2 parts
  let partOther (i : Fin n) : Finset ℕ := usedVerts L[i] \ ({a, b} : Finset ℕ)
  let shared : Finset ℕ :=
    (usedVerts F \ {a, b}).filter (fun x => 2 ≤ (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card)
  let S_i (i : Fin n) : Finset ℕ := partOther i ∩ shared
  let O_i (i : Fin n) : Finset ℕ := partOther i \ shared
  -- Key per-part inequality (2) in doubled units: `4 * |O_i| + 2 * |S_i| ≤ (q - 1) * |L[i]|`
  have hbound_part : ∀ i : Fin n,
      4 * (O_i i).card + 2 * (S_i i).card ≤ (q - 1) * L[i].card := by
    intro i
    have hUi : IsUniform q L[i] := isUniform_of_le hF (hpart_le i)
    have hUi' : IsUniform q (mergeFamily a b L[i]) := isUniform_merge a b hUi
    have hEven_i : Even L[i].card := by
      have h := (closed_balanced (by omega) hUi' (hpart_min' i).2.1).2
      rwa [card_mergeFamily] at h
    -- Private points `x ∈ O_i i` do not occur in any other part `j ≠ i`
    have hpriv_disj : ∀ x ∈ O_i i, ∀ j : Fin n, j ≠ i → x ∉ usedVerts L[j] := by
      intro x hx j hji hxLj
      rw [Finset.mem_sdiff] at hx
      rcases hx with ⟨hxPO, hxNotSh⟩
      have hxF : x ∈ usedVerts F \ {a, b} := by
        rw [Finset.mem_sdiff] at hxPO ⊢
        exact ⟨usedVerts_mono (hpart_le i) hxPO.1, hxPO.2⟩
      have hxPOj : x ∈ partOther j := Finset.mem_sdiff.mpr ⟨hxLj, (Finset.mem_sdiff.mp hxPO).2⟩
      apply hxNotSh
      rw [Finset.mem_filter]
      refine ⟨hxF, ?_⟩
      have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k : Fin n => x ∈ partOther k) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_filter]
        rcases hk with rfl | rfl
        · exact ⟨Finset.mem_univ _, hxPO⟩
        · exact ⟨Finset.mem_univ _, hxPOj⟩
      have hc := Finset.card_le_card hpair
      rwa [Finset.card_pair hji.symm] at hc
    by_cases hs1 : (S_i i).card ≤ 1
    · -- Case 1: `s_i ≤ 1`: apply `ihO` to `L[i]` with roots `R_i = {a, b} ∪ S_i i`
      let R_i : Finset ℕ := {a, b} ∪ S_i i
      have hBdry_i : BdrySupp L[i] R_i := by
        have haux : ∀ x y, x ∉ R_i → boundary L[i] x y = 0 := by
          intro x y hxRi
          by_cases hxLi : x ∈ usedVerts L[i]
          · have hxab : x ∉ ({a, b} : Finset ℕ) := fun h => hxRi (Finset.mem_union_left _ h)
            have hxSi : x ∉ S_i i := fun h => hxRi (Finset.mem_union_right _ h)
            have hxOi : x ∈ O_i i := by
              have hxPO : x ∈ partOther i := Finset.mem_sdiff.mpr ⟨hxLi, hxab⟩
              exact Finset.mem_sdiff.mpr ⟨hxPO, fun hsh => hxSi (Finset.mem_inter.mpr ⟨hxPO, hsh⟩)⟩
            have hsumF : ∑ k : Fin n, boundary L[k] x y = 0 := by
              have h1 := hFmin.2.1 x y
              rw [← hL_sum, boundary_sum_list, list_sum_eq_fin_sum] at h1
              have h2 : ∑ k : Fin (L.map (fun G => boundary G x y)).length,
                  (L.map (fun G => boundary G x y))[k] = ∑ k : Fin n, boundary L[k] x y := by
                refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun k _ => ?_
                simp
              rwa [h2] at h1
            rw [Finset.sum_eq_single i] at hsumF
            · exact hsumF
            · intro j _ hji
              exact boundary_eq_zero_of_not_mem_usedVerts (hpriv_disj x hxOi j hji)
            · intro h; exact absurd (Finset.mem_univ i) h
          · exact boundary_eq_zero_of_not_mem_usedVerts hxLi
        intro x y hxy
        rcases hxy with hx | hy
        · exact haux x y hx
        · rw [boundary_comm]; exact haux y x hy
      have hIH := ihO L[i] R_i (hpart_lt i) hUi (hpart_ne i) (hpart_noCl i) hBdry_i
      have heta : eta2 q L[i].card = 4 := by
        unfold eta2
        split_ifs with h
        · exact absurd hEven_i (Nat.not_even_iff_odd.mpr h.2)
        · rfl
      have hOeq : usedVerts L[i] \ R_i = O_i i := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, O_i, S_i, partOther, R_i, Finset.mem_inter]
        tauto
      rw [hOeq, heta] at hIH
      omega
    · push Not at hs1
      by_cases hgt2 : 2 < L[i].card
      · -- Case 2: `s_i ≥ 2` and `|L[i]| > 2`: apply `ihC` to `mergeFamily a b L[i]`
        have hlt' : (mergeFamily a b L[i]).card < F.card := by
          rw [card_mergeFamily]; exact hpart_lt i
        have hgt2' : 2 < (mergeFamily a b L[i]).card := by
          rw [card_mergeFamily]; exact hgt2
        have hIH := ihC (mergeFamily a b L[i]) hlt' hUi' (hpart_min' i) hgt2'
        rw [card_mergeFamily] at hIH
        -- Count `|usedVerts (mergeFamily a b L[i])| = 1 + |O_i i| + |S_i i|`
        have hv_eq : usedVerts (mergeFamily a b L[i]) = insert a (partOther i) := by
          apply Finset.ext; intro u
          rw [usedVerts_mergeFamily, Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff]
          constructor
          · rintro ⟨x, hxL, rfl⟩
            by_cases hxb : x = b
            · left; simp [mergeFn, hxb]
            · by_cases hxa : x = a
              · left; simp [mergeFn, hxa, hab]
              · right; refine ⟨?_, ?_⟩
                · simpa [mergeFn, hxb] using hxL
                · simp [mergeFn, hxb, hxa]
          · rintro (rfl | ⟨huL, huab⟩)
            · have := hpart_uses_a i
              rw [usedVerts_mergeFamily] at this
              exact Finset.mem_image.mp this
            · have hub : u ≠ b := fun h => huab (by simp [h])
              exact ⟨u, huL, by simp [mergeFn, hub]⟩
        have ha_not_PO : a ∉ partOther i := by simp [partOther]
        have hPO_card : (partOther i).card = (O_i i).card + (S_i i).card := by
          have := Finset.card_sdiff_add_card_inter (partOther i) shared
          exact this.symm
        rw [hv_eq, Finset.card_insert_of_notMem ha_not_PO, hPO_card] at hIH
        omega
      · -- Case 3: `|L[i]| = 2`: projected blocks are identical, so `O_i i = ∅` and `|S_i i| ≤ q - 1`
        have hcard2 : L[i].card = 2 := by
          have hpos : 0 < L[i].card := Multiset.card_pos.mpr (hpart_ne i)
          rcases hEven_i with ⟨k, hk⟩; omega
        -- Extract the two blocks `(true, B₁)` and `(false, B₂)` of `L[i]`
        have hsc0 : signedCard L[i] = 0 := by
          have h := (closed_balanced (by omega) hUi' (hpart_min' i).2.1).1
          simp [signedCard, mergeFamily, Multiset.map_map] at h ⊢
          exact h
        obtain ⟨sb₁, hsb₁_mem⟩ := Multiset.exists_mem_of_ne_zero (hpart_ne i)
        let rest := L[i].erase sb₁
        have hLi_eq : L[i] = sb₁ ::ₘ rest := (Multiset.cons_erase hsb₁_mem).symm
        have hrest_card : rest.card = 1 := by
          have h1 : rest.card = L[i].card - 1 := Multiset.card_erase_of_mem hsb₁_mem
          omega
        obtain ⟨sb₂, hrest_eq⟩ := Multiset.card_eq_one.mp hrest_card
        rw [hrest_eq] at hLi_eq
        -- One block is `true` and one is `false`
        have hsigns : (sb₁.1 = true ∧ sb₂.1 = false) ∨ (sb₁.1 = false ∧ sb₂.1 = true) := by
          rw [hLi_eq] at hsc0
          rcases sb₁ with ⟨s₁, B₁⟩; rcases sb₂ with ⟨s₂, B₂⟩
          cases s₁ <;> cases s₂ <;> simp [signedCard, signVal] at hsc0 ⊢
        -- Normalize to `A` (positive) and `B` (negative)
        have hexAB : ∃ A B : Multiset ℕ, L[i] = {(true, A), (false, B)} := by
          rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨sb₁.2, sb₂.2, ?_⟩
            rw [hLi_eq]; rcases sb₁ with ⟨s₁, A⟩; rcases sb₂ with ⟨s₂, B⟩; simp_all
          · refine ⟨sb₂.2, sb₁.2, ?_⟩
            rw [hLi_eq]; rcases sb₁ with ⟨s₁, B⟩; rcases sb₂ with ⟨s₂, A⟩
            dsimp only at h1 h2; subst h1 h2
            exact Multiset.pair_comm (false, B) (true, A)
        obtain ⟨A, B, hAB⟩ := hexAB
        have hAcard : A.card = q := hUi (true, A) (by rw [hAB]; simp)
        have hBcard : B.card = q := hUi (false, B) (by rw [hAB]; simp)
        -- Their projections under `mergeFn a b` are equal (since `mergeFamily a b L[i]` is closed)
        have hproj_eq : A.map (mergeFn a b) = B.map (mergeFn a b) := by
          apply eq_of_ordPairCount_eq (q := q) (by omega) (by simpa using hAcard) (by simpa using hBcard)
          intro x y
          have h0 := (hpart_min' i).2.1 x y
          rw [hAB] at h0
          simp [mergeFamily, boundary, signVal] at h0
          linarith
        -- `A ≠ B` because `L[i]` is not closed
        have hABne : A ≠ B := by
          intro heq
          subst heq
          apply hpart_noCl i L[i] le_rfl (hpart_ne i)
          rw [hAB]; exact isClosed_identical_pair A
        -- For every `x ∉ {a, b}`, `A.count x = B.count x`
        have hcount_other : ∀ x, x ≠ a → x ≠ b → A.count x = B.count x := by
          intro x hxa hxb
          have h1 := congrArg (fun M => M.count x) hproj_eq
          have hmap_cnt : ∀ M : Multiset ℕ, (M.map (mergeFn a b)).count x = M.count x := by
            intro M
            induction M using Multiset.induction_on with
            | empty => simp
            | cons z M ih =>
              rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
              by_cases hzx : z = x
              · subst hzx; simp [mergeFn, hxb]
              · have hne : mergeFn a b z ≠ x := by
                  simp only [mergeFn]
                  split_ifs with hzb
                  · exact Ne.symm hxa
                  · exact hzx
                simp [Ne.symm hzx, Ne.symm hne]
          rwa [hmap_cnt A, hmap_cnt B] at h1
        -- Therefore `A.count a ≠ B.count a`
        have hcount_a_ne : A.count a ≠ B.count a := by
          intro hca
          have hcb : A.count b = B.count b := by
            have h1 := congrArg (fun M => M.count a) hproj_eq
            have hmap_a : ∀ M : Multiset ℕ, (M.map (mergeFn a b)).count a = M.count a + M.count b := by
              intro M
              induction M using Multiset.induction_on with
              | empty => simp
              | cons z M ih =>
                rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, ih]
                by_cases hza : z = a
                · subst hza; simp [mergeFn, hab, Ne.symm hab]; omega
                · by_cases hzb : z = b
                  · subst hzb; simp [mergeFn, hab]; omega
                  · simp [mergeFn, hzb, Ne.symm hza, Ne.symm hzb]
            rw [hmap_a A, hmap_a B, hca] at h1
            omega
          apply hABne
          ext x
          by_cases hxa : x = a
          · subst hxa; exact hca
          · by_cases hxb : x = b
            · subst hxb; exact hcb
            · exact hcount_other x hxa hxb
        -- Every `x ∈ partOther i` has `boundary L[i] a x ≠ 0`, hence cannot lie in `O_i i`!
        have hOi_empty : O_i i = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hxOi
          have hxPO : x ∈ partOther i := (Finset.mem_sdiff.mp hxOi).1
          rw [Finset.mem_sdiff] at hxPO
          have hxa : x ≠ a := fun h => hxPO.2 (by simp [h])
          have hxb : x ≠ b := fun h => hxPO.2 (by simp [h])
          have hcnt_pos : 0 < A.count x := by
            rcases mem_usedVerts_iff.mp hxPO.1 with ⟨sb, hsb, hxsb⟩
            rw [hAB] at hsb
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsb
            rcases hsb with rfl | rfl
            · exact Multiset.count_pos.mpr hxsb
            · rw [hcount_other x hxa hxb]
              exact Multiset.count_pos.mpr hxsb
          have hbdry_ne : boundary L[i] a x ≠ 0 := by
            rw [hAB, boundary_pair]
            simp only [signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
              ordPairCount, Ne.symm hxa]
            rw [hcount_other x hxa hxb]
            have h1 : ((A.count a : ℤ) - (B.count a : ℤ)) * (B.count x : ℤ) ≠ 0 := by
              apply mul_ne_zero
              · omega
              · have : 0 < B.count x := by rwa [← hcount_other x hxa hxb]
                omega
            intro heq; apply h1; linarith
          have hsumF : ∑ k : Fin n, boundary L[k] a x = 0 := by
            have h1 := hFmin.2.1 a x
            rw [← hL_sum, boundary_sum_list, list_sum_eq_fin_sum] at h1
            have h2 : ∑ k : Fin (L.map (fun G => boundary G a x)).length,
                (L.map (fun G => boundary G a x))[k] = ∑ k : Fin n, boundary L[k] a x := by
              refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun k _ => ?_
              simp
            rwa [h2] at h1
          rw [Finset.sum_eq_single i] at hsumF
          · exact hbdry_ne hsumF
          · intro j _ hji
            rw [boundary_comm]
            exact boundary_eq_zero_of_not_mem_usedVerts (hpriv_disj x hxOi j hji)
          · intro h; exact absurd (Finset.mem_univ i) h
        -- Also `|S_i i| ≤ |partOther i| ≤ q - 1` (since `a` or `b` appears in `A`)
        have hSi_le : (S_i i).card ≤ q - 1 := by
          have hsub : partOther i ⊆ (A.toFinset.erase a).erase b := by
            intro x hx
            rw [Finset.mem_sdiff] at hx
            have hxa : x ≠ a := fun h => hx.2 (by simp [h])
            have hxb : x ≠ b := fun h => hx.2 (by simp [h])
            rw [Finset.mem_erase, Finset.mem_erase, Multiset.mem_toFinset]
            refine ⟨hxb, hxa, ?_⟩
            rcases mem_usedVerts_iff.mp hx.1 with ⟨sb, hsb, hxsb⟩
            rw [hAB] at hsb
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsb
            rcases hsb with rfl | rfl
            · exact hxsb
            · exact Multiset.count_pos.mp (by rw [hcount_other x hxa hxb]; exact Multiset.count_pos.mpr hxsb)
          -- At least one of `a, b` is in `A` (since `a ∈ usedVerts (mergeFamily a b L[i])` and `proj(A) = proj(B)`)
          have habA : a ∈ A ∨ b ∈ A := by
            have ha' := hpart_uses_a i
            rw [usedVerts_mergeFamily] at ha'
            rcases Finset.mem_image.mp ha' with ⟨z, hzL, hza⟩
            -- `a ∈ A.map (mergeFn a b)` since `A.map = B.map`
            have ha_in_proj : a ∈ A.map (mergeFn a b) := by
              rcases mem_usedVerts_iff.mp hzL with ⟨sb, hsb, hzsb⟩
              rw [hAB] at hsb
              simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsb
              rcases hsb with rfl | rfl
              · exact Multiset.mem_map.mpr ⟨z, hzsb, hza⟩
              · rw [hproj_eq]; exact Multiset.mem_map.mpr ⟨z, hzsb, hza⟩
            rcases Multiset.mem_map.mp ha_in_proj with ⟨w, hwA, hwa⟩
            simp only [mergeFn] at hwa
            split_ifs at hwa with hwb
            · exact Or.inr (hwb ▸ hwA)
            · exact Or.inl (hwa ▸ hwA)
          have hcard_er : ((A.toFinset.erase a).erase b).card ≤ q - 1 := by
            have hleA : A.toFinset.card ≤ q := hAcard ▸ Multiset.toFinset_card_le A
            rcases habA with haA | hbA
            · have h1 : (A.toFinset.erase a).card = A.toFinset.card - 1 :=
                Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr haA)
              have h2 : ((A.toFinset.erase a).erase b).card ≤ (A.toFinset.erase a).card :=
                Finset.card_erase_le
              omega
            · have h1 : (A.toFinset.erase b).card = A.toFinset.card - 1 :=
                Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr hbA)
              have h2 : ((A.toFinset.erase a).erase b).card ≤ (A.toFinset.erase b).card := by
                rw [Finset.erase_right_comm]
                exact Finset.card_erase_le
              omega
          exact ((Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_le_card hsub)).trans hcard_er
        rw [hOi_empty, hcard2]
        simp only [Finset.card_empty, mul_zero, zero_add]
        omega
  -- Sum `hbound_part` over all `i : Fin n`
  have hsum_ineq : ∑ i : Fin n, (4 * (O_i i).card + 2 * (S_i i).card) ≤
      ∑ i : Fin n, (q - 1) * L[i].card :=
    Finset.sum_le_sum fun i _ => hbound_part i
  -- Evaluate RHS = `(q - 1) * F.card`
  have hRHS : ∑ i : Fin n, (q - 1) * L[i].card = (q - 1) * F.card := by
    rw [← Finset.mul_sum, ← hL_sum, card_list_sum]
  -- Count `|usedVerts F \ {a, b}|`: every element is either in `shared` (counted ≥ 2 times in `∑ |S_i|`)
  -- or non-shared (counted ≥ 1 time in `∑ |O_i|`)
  have hused_ab : {a, b} ⊆ usedVerts F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb
    · rw [hxa]; exact mem_usedVerts_iff.mpr ⟨(true, W + {a}), hpos, by simp⟩
    · rw [hxb]; exact mem_usedVerts_iff.mpr ⟨(false, W + {b}), hneg, by simp⟩
  have hcard_V : (usedVerts F).card = (usedVerts F \ {a, b}).card + 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hused_ab
    have h2 : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab
    omega
  have hshared_sum : 2 * shared.card ≤ ∑ i : Fin n, (S_i i).card := by
    have hswap : ∑ i : Fin n, (S_i i).card =
        ∑ x ∈ shared, (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card := by
      have h1 : ∀ i : Fin n, (S_i i).card = ∑ x ∈ shared, if x ∈ partOther i then 1 else 0 :=
        fun i => card_inter_eq_sum_boole (partOther i) shared
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]
    rw [hswap]
    calc 2 * shared.card = ∑ _x ∈ shared, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ shared, (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
  have hother_sum : ((usedVerts F \ {a, b}) \ shared).card ≤ ∑ i : Fin n, (O_i i).card := by
    have hswap : ∑ i : Fin n, (O_i i).card =
        ∑ x ∈ (usedVerts F \ {a, b}) \ shared,
          (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card := by
      have h1 : ∀ i : Fin n, (O_i i).card =
          ∑ x ∈ (usedVerts F \ {a, b}) \ shared, if x ∈ partOther i then 1 else 0 := fun i =>
        card_sdiff_eq_sum_boole (partOther i) shared ((usedVerts F \ {a, b}) \ shared)
          (fun x hx => by
            rw [Finset.mem_sdiff] at hx ⊢
            exact ⟨Finset.mem_sdiff.mpr ⟨usedVerts_mono (hpart_le i) (Finset.mem_sdiff.mp hx.1).1,
              (Finset.mem_sdiff.mp hx.1).2⟩, hx.2⟩)
          Finset.sdiff_disjoint
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]
    rw [hswap]
    calc ((usedVerts F \ {a, b}) \ shared).card =
          ∑ _x ∈ (usedVerts F \ {a, b}) \ shared, 1 := by simp
      _ ≤ ∑ x ∈ (usedVerts F \ {a, b}) \ shared,
            (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxF : x ∈ usedVerts F := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
          have hxab : x ∉ ({a, b} : Finset ℕ) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
          rcases mem_usedVerts_iff.mp hxF with ⟨sb, hsb, hxsb⟩
          rw [← hL_sum] at hsb
          obtain ⟨P, hPL, hsbP⟩ := mem_list_sum_multiset hsb
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hPL
          exact Finset.card_pos.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨mem_usedVerts_iff.mpr ⟨sb, hsbP, hxsb⟩, hxab⟩⟩⟩
  have hpart_V : ((usedVerts F \ {a, b}) \ shared).card + shared.card = (usedVerts F \ {a, b}).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [hRHS, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ineq
  omega

/-! ### Section 3: Maximal Disjoint Twin Pairs, Residual Family, and Multiplicity-2 Nonroots -/

/-- Extract a maximal collection of disjoint twin pairs `T` from `F`, leaving a twin-free residual `F_res`. -/
lemma exists_max_twin_decomp {q : ℕ} (hq : 2 ≤ q) (F : SignedFamily) (hF : IsUniform q F) :
    ∃ (T : Multiset (Multiset ℕ × ℕ × ℕ)) (F_res : SignedFamily),
      F = twinFamily T + F_res ∧
      (∀ t ∈ T, t.1.card = q - 1 ∧ t.2.1 ≠ t.2.2) ∧
      (∀ W a b, ¬ HasTwinWith F_res W a b) := by
  suffices ∀ n (F : SignedFamily), F.card ≤ n → IsUniform q F →
      ∃ (T : Multiset (Multiset ℕ × ℕ × ℕ)) (F_res : SignedFamily),
        F = twinFamily T + F_res ∧
        (∀ t ∈ T, t.1.card = q - 1 ∧ t.2.1 ≠ t.2.2) ∧
        (∀ W a b, ¬ HasTwinWith F_res W a b) from
    this F.card F le_rfl hF
  intro n
  induction n with
  | zero =>
    intro F hcard _
    have h0 : F = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨0, 0, by simp [twinFamily, h0], by simp, ?_⟩
    intro W a b h; exact Multiset.notMem_zero _ h.2.1
  | succ n ih =>
    intro F hcard hF
    by_cases htw : ∃ W a b, HasTwinWith F W a b
    · rcases htw with ⟨W, a, b, hab, hpos, hneg⟩
      have hP₀le : twinPairBlocks W a b ≤ F := by
        rw [Multiset.le_iff_count]
        intro sb
        by_cases h1 : sb = (true, W + {a})
        · subst h1
          have hne : (true, W + {a}) ≠ (false, W + {b}) := by simp
          simp [twinPairBlocks, hne]
          exact Multiset.count_pos.mpr hpos
        · by_cases h2 : sb = (false, W + {b})
          · subst h2
            have hne : (false, W + {b}) ≠ (true, W + {a}) := by simp
            simp [twinPairBlocks, hne]
            exact Multiset.count_pos.mpr hneg
          · simp [twinPairBlocks, h1, h2]
      have hWcard : W.card = q - 1 := by
        have h1 := hF (true, W + {a}) hpos
        simp at h1; omega
      have hrem_card : (F - twinPairBlocks W a b).card ≤ n := by
        have h1 := Multiset.card_sub hP₀le
        have h2 : (twinPairBlocks W a b).card = 2 := by simp [twinPairBlocks]
        omega
      have hrem_unif : IsUniform q (F - twinPairBlocks W a b) :=
        isUniform_of_le hF (Multiset.sub_le_self _ _)
      obtain ⟨T, F_res, hEq, hTvalid, hRes⟩ := ih (F - twinPairBlocks W a b) hrem_card hrem_unif
      refine ⟨(W, a, b) ::ₘ T, F_res, ?_, ?_, hRes⟩
      · have h1 : twinFamily ((W, a, b) ::ₘ T) = twinPairBlocks W a b + twinFamily T := by
          simp [twinFamily]
        rw [h1, add_assoc, ← hEq, add_tsub_cancel_of_le hP₀le]
      · intro t ht
        rcases Multiset.mem_cons.mp ht with rfl | htT
        · exact ⟨hWcard, hab⟩
        · exact hTvalid t htT
    · push Not at htw
      exact ⟨0, F, by simp [twinFamily], by simp, htw⟩

/-- If `F_res` has no identical opposite blocks and no twin pairs, then opposite blocks in `F_res`
intersect in at most `q - 2` elements. -/
lemma residual_inter_le {q : ℕ} (hq : 2 ≤ q) {F_res : SignedFamily}
    (hU : IsUniform q F_res) (hNoId : ¬ HasIdenticalOpp F_res)
    (hNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {A B : Multiset ℕ} (hA : (true, A) ∈ F_res) (hB : (false, B) ∈ F_res) :
    (A ∩ B).card ≤ q - 2 := by
  have hAc : A.card = q := hU (true, A) hA
  have hBc : B.card = q := hU (false, B) hB
  have hle : (A ∩ B).card ≤ q := (Multiset.card_le_card Multiset.inter_le_left).trans (le_of_eq hAc)
  by_contra hgt
  push Not at hgt
  have hcases : (A ∩ B).card = q ∨ (A ∩ B).card = q - 1 := by omega
  rcases hcases with heq | hq1
  · have hAB : A = B := by
      have h1 : A ∩ B = A := Multiset.eq_of_le_of_card_le Multiset.inter_le_left (by omega)
      have h2 : A ∩ B = B := Multiset.eq_of_le_of_card_le Multiset.inter_le_right (by omega)
      exact h1.symm.trans h2
    exact hNoId ⟨A, hA, hAB ▸ hB⟩
  · let W := A ∩ B
    have hWA : W ≤ A := Multiset.inter_le_left
    have hWB : W ≤ B := Multiset.inter_le_right
    have hAW1 : (A - W).card = 1 := by rw [Multiset.card_sub hWA, hAc, hq1]; omega
    have hBW1 : (B - W).card = 1 := by rw [Multiset.card_sub hWB, hBc, hq1]; omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hAW1
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hBW1
    have hAeq : A = W + {a} := by rw [← ha, add_tsub_cancel_of_le hWA]
    have hBeq : B = W + {b} := by rw [← hb, add_tsub_cancel_of_le hWB]
    have hab : a ≠ b := by
      intro h; subst h
      exact hNoId ⟨W + {a}, hAeq ▸ hA, hBeq ▸ hB⟩
    exact hNoTw W a b ⟨hab, hAeq ▸ hA, hBeq ▸ hB⟩

/-- Every nonroot `x ∈ usedVerts F \ R` in a uniform family (`q ≥ 2`, no identical opposite blocks)
has `posCount F x = negCount F x ≥ 2`. -/
lemma nonroot_count_ge_two {q : ℕ} (hq : 2 ≤ q) {F : SignedFamily} {R : Finset ℕ}
    (hF : IsUniform q F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    {x : ℕ} (hxV : x ∈ usedVerts F) (hxR : x ∉ R) :
    2 ≤ posCount F x := by
  have heq := nonroot_posCount_eq_negCount hq hF hBdry hxR
  have hpos : 0 < posCount F x := by
    rcases mem_usedVerts_iff.mp hxV with ⟨⟨s, B⟩, hsb, hxsb⟩
    have hc : 0 < B.count x := Multiset.count_pos.mpr hxsb
    cases s
    · have hn : 0 < negCount F x := by
        unfold negCount
        have hmem : B.count x ∈ F.map (fun sb => if sb.1 then 0 else sb.2.count x) :=
          Multiset.mem_map.mpr ⟨(false, B), hsb, rfl⟩
        exact Nat.lt_of_lt_of_le hc (Multiset.le_sum_of_mem hmem)
      omega
    · unfold posCount
      have hmem : B.count x ∈ F.map (fun sb => if sb.1 then sb.2.count x else 0) :=
        Multiset.mem_map.mpr ⟨(true, B), hsb, rfl⟩
      exact Nat.lt_of_lt_of_le hc (Multiset.le_sum_of_mem hmem)
  by_contra hlt
  have h1 : posCount F x = 1 := by omega
  have h1n : negCount F x = 1 := by omega
  -- Extract the unique positive block `A` and unique negative block `B` containing `x`
  have hex_pos : ∃ A : Multiset ℕ, (true, A) ∈ F ∧ A.count x = 1 ∧
      ∀ sb ∈ F.erase (true, A), sb.1 = true → sb.2.count x = 0 := by
    have hne0 : ∃ sb ∈ F, sb.1 = true ∧ 0 < sb.2.count x := by
      by_contra hall; push Not at hall
      have hz : posCount F x = 0 := by
        unfold posCount
        rw [Multiset.sum_eq_zero_iff]
        intro k hk
        rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
        split_ifs with hs
        · exact Nat.eq_zero_of_le_zero (hall sb hsb hs)
        · rfl
      omega
    rcases hne0 with ⟨⟨s, A⟩, hsb, rfl, hcpos⟩
    dsimp only at hcpos
    have hsplit : F = (true, A) ::ₘ F.erase (true, A) := (Multiset.cons_erase hsb).symm
    have hsum : posCount F x = A.count x + posCount (F.erase (true, A)) x := by
      conv_lhs => rw [hsplit]
      simp [posCount]
    have hAc1 : A.count x = 1 := by omega
    have hrest0 : posCount (F.erase (true, A)) x = 0 := by omega
    refine ⟨A, hsb, hAc1, fun sb hsb' hs => ?_⟩
    have hle := Multiset.le_sum_of_mem
      (Multiset.mem_map.mpr ⟨sb, hsb', by simp [hs]⟩ :
        sb.2.count x ∈ (F.erase (true, A)).map (fun t => if t.1 then t.2.count x else 0))
    change _ ≤ posCount (F.erase (true, A)) x at hle
    omega
  have hex_neg : ∃ B : Multiset ℕ, (false, B) ∈ F ∧ B.count x = 1 ∧
      ∀ sb ∈ F.erase (false, B), sb.1 = false → sb.2.count x = 0 := by
    have hne0 : ∃ sb ∈ F, sb.1 = false ∧ 0 < sb.2.count x := by
      by_contra hall; push Not at hall
      have hz : negCount F x = 0 := by
        unfold negCount
        rw [Multiset.sum_eq_zero_iff]
        intro k hk
        rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
        split_ifs with hs
        · rfl
        · exact Nat.eq_zero_of_le_zero (hall sb hsb (Bool.eq_false_iff.mpr hs))
      omega
    rcases hne0 with ⟨⟨s, B⟩, hsb, rfl, hcpos⟩
    dsimp only at hcpos
    have hsplit : F = (false, B) ::ₘ F.erase (false, B) := (Multiset.cons_erase hsb).symm
    have hsum : negCount F x = B.count x + negCount (F.erase (false, B)) x := by
      conv_lhs => rw [hsplit]
      simp [negCount]
    have hBc1 : B.count x = 1 := by omega
    have hrest0 : negCount (F.erase (false, B)) x = 0 := by omega
    refine ⟨B, hsb, hBc1, fun sb hsb' hs => ?_⟩
    have hle := Multiset.le_sum_of_mem
      (Multiset.mem_map.mpr ⟨sb, hsb', by simp [hs]⟩ :
        sb.2.count x ∈ (F.erase (false, B)).map (fun t => if t.1 then 0 else t.2.count x))
    change _ ≤ negCount (F.erase (false, B)) x at hle
    omega
  rcases hex_pos with ⟨A, hA, hAc, hArest⟩
  rcases hex_neg with ⟨B, hB, hBc, hBrest⟩
  have hAB : A = B := by
    ext y
    by_cases hyx : y = x
    · subst hyx; omega
    · have h0 : boundary F x y = 0 := hBdry x y (Or.inl hxR)
      -- Every block other than `(true, A)` and `(false, B)` has `count x = 0`
      have hpair : ({(true, A), (false, B)} : SignedFamily) ≤ F := by
        rw [Multiset.le_iff_count]
        intro sb
        by_cases h1 : sb = (true, A)
        · subst h1
          have hne : (true, A) ≠ (false, B) := by simp
          simp [hne]
          exact Multiset.count_pos.mpr hA
        · by_cases h2 : sb = (false, B)
          · subst h2
            have hne : (false, B) ≠ (true, A) := by simp
            simp [hne]
            exact Multiset.count_pos.mpr hB
          · simp [h1, h2]
      have hrem_zero : boundary (F - {(true, A), (false, B)}) x y = 0 := by
        unfold boundary
        refine multiset_map_sum_eq_zero fun sb hsb => ?_
        have hcx0 : sb.2.count x = 0 := by
          cases hs : sb.1
          · exact hBrest sb (Multiset.mem_of_le (multiset_sub_le_erase (by simp)) hsb) hs
          · exact hArest sb (Multiset.mem_of_le (multiset_sub_le_erase (by simp)) hsb) hs
        simp [ordPairCount, Ne.symm hyx, hcx0]
      rw [← add_tsub_cancel_of_le hpair, boundary_add, hrem_zero, add_zero, boundary_pair] at h0
      have h0' : (A.count y : ℤ) - (B.count y : ℤ) = 0 := by
        simp only [signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
          ordPairCount, Ne.symm hyx, hAc, hBc, Nat.cast_one] at h0
        linarith
      omega
  exact hNoId ⟨A, hA, hAB ▸ hB⟩

/-- Helper: extract the two positive (or negative) blocks at a multiplicity-2 nonroot `x`,
showing that `x` occurs with multiplicity `1` in each of two blocks on each side, and
`(A₁ - {x}) + (A₂ - {x}) = (B₁ - {x}) + (B₂ - {x})`. -/
lemma mult_two_nonroot_blocks {q : ℕ} (hq : 2 ≤ q) {F : SignedFamily} {R : Finset ℕ}
    (hF : IsUniform q F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    {x : ℕ} (hxR : x ∉ R) (hcnt : posCount F x = 2) :
    ∃ A₁ A₂ B₁ B₂ : Multiset ℕ,
      ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) ≤ F ∧
      A₁.count x = 1 ∧ A₂.count x = 1 ∧ B₁.count x = 1 ∧ B₂.count x = 1 ∧
      (∀ sb ∈ F - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}, sb.2.count x = 0) ∧
      (A₁ - {x}) + (A₂ - {x}) = (B₁ - {x}) + (B₂ - {x}) := by
  have hncnt : negCount F x = 2 := by
    have := nonroot_posCount_eq_negCount hq hF hBdry hxR; omega
  -- Helper to extract all blocks of a given sign containing `x` when their total count is 2
  have hex_side : ∀ (s : Bool), (F.map (fun sb => if sb.1 = s then sb.2.count x else 0)).sum = 2 →
      (∃ C : Multiset ℕ, (s, C) ∈ F ∧ C.count x = 2 ∧
        ∀ sb ∈ F.erase (s, C), sb.1 = s → sb.2.count x = 0) ∨
      (∃ C₁ C₂ : Multiset ℕ, ({(s, C₁), (s, C₂)} : SignedFamily) ≤ F ∧
        C₁.count x = 1 ∧ C₂.count x = 1 ∧
        ∀ sb ∈ F - {(s, C₁), (s, C₂)}, sb.1 = s → sb.2.count x = 0) := by
    intro s hsum
    have hne : ∃ sb ∈ F, sb.1 = s ∧ 0 < sb.2.count x := by
      by_contra hall; push Not at hall
      have hz : (F.map (fun sb => if sb.1 = s then sb.2.count x else 0)).sum = 0 := by
        rw [Multiset.sum_eq_zero_iff]
        intro k hk; rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
        split_ifs with hs
        · exact Nat.eq_zero_of_le_zero (hall sb hsb hs)
        · rfl
      omega
    rcases hne with ⟨⟨s₀, C₁⟩, hC₁, rfl, hC₁pos⟩
    dsimp only at hC₁pos
    have hsplit1 : F = (s₀, C₁) ::ₘ F.erase (s₀, C₁) := (Multiset.cons_erase hC₁).symm
    have hs1 : C₁.count x + ((F.erase (s₀, C₁)).map (fun sb => if sb.1 = s₀ then sb.2.count x else 0)).sum = 2 := by
      conv_rhs => rw [← hsum, hsplit1]
      simp
    by_cases hC12 : C₁.count x = 2
    · left
      refine ⟨C₁, hC₁, hC12, fun sb hsb hss => ?_⟩
      have hle := Multiset.le_sum_of_mem
        (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hss]⟩ :
          sb.2.count x ∈ (F.erase (s₀, C₁)).map (fun t => if t.1 = s₀ then t.2.count x else 0))
      omega
    · right
      have hC11 : C₁.count x = 1 := by omega
      have hrem1 : ((F.erase (s₀, C₁)).map (fun sb => if sb.1 = s₀ then sb.2.count x else 0)).sum = 1 := by omega
      have hne2 : ∃ sb ∈ F.erase (s₀, C₁), sb.1 = s₀ ∧ 0 < sb.2.count x := by
        by_contra hall; push Not at hall
        have hz : ((F.erase (s₀, C₁)).map (fun sb => if sb.1 = s₀ then sb.2.count x else 0)).sum = 0 := by
          rw [Multiset.sum_eq_zero_iff]
          intro k hk; rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
          split_ifs with hs
          · exact Nat.eq_zero_of_le_zero (hall sb hsb hs)
          · rfl
        omega
      rcases hne2 with ⟨⟨s₁, C₂⟩, hC₂, rfl, hC₂pos⟩
      dsimp only at hC₂pos
      have hsplit2 : F.erase (s₁, C₁) = (s₁, C₂) ::ₘ (F.erase (s₁, C₁)).erase (s₁, C₂) :=
        (Multiset.cons_erase hC₂).symm
      have hs2 : C₂.count x + (((F.erase (s₁, C₁)).erase (s₁, C₂)).map
          (fun sb => if sb.1 = s₁ then sb.2.count x else 0)).sum = 1 := by
        conv_rhs => rw [← hrem1, hsplit2]
        simp
      have hC21 : C₂.count x = 1 := by omega
      have hpair_le : ({(s₁, C₁), (s₁, C₂)} : SignedFamily) ≤ F := by
        rw [hsplit1, hsplit2]
        exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
      have hsub_eq : F - {(s₁, C₁), (s₁, C₂)} = (F.erase (s₁, C₁)).erase (s₁, C₂) := by
        apply add_left_cancel (a := ({(s₁, C₁), (s₁, C₂)} : SignedFamily))
        rw [add_tsub_cancel_of_le hpair_le]
        have hrhs : {(s₁, C₁), (s₁, C₂)} + (F.erase (s₁, C₁)).erase (s₁, C₂) =
            (s₁, C₁) ::ₘ (s₁, C₂) ::ₘ (F.erase (s₁, C₁)).erase (s₁, C₂) := by
          simp [Multiset.insert_eq_cons]
        rw [hrhs, ← hsplit2, ← hsplit1]
      refine ⟨C₁, C₂, hpair_le, hC11, hC21, fun sb hsb hss => ?_⟩
      rw [hsub_eq] at hsb
      have hle := Multiset.le_sum_of_mem
        (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hss]⟩ :
          sb.2.count x ∈ ((F.erase (s₁, C₁)).erase (s₁, C₂)).map (fun t => if t.1 = s₁ then t.2.count x else 0))
      omega
  have hpos_sum : (F.map (fun sb => if sb.1 = true then sb.2.count x else 0)).sum = 2 := by
    simpa [posCount] using hcnt
  have hneg_sum : (F.map (fun sb => if sb.1 = false then sb.2.count x else 0)).sum = 2 := by
    have : (F.map (fun sb => if sb.1 = false then sb.2.count x else 0)) =
        (F.map (fun sb => if sb.1 then 0 else sb.2.count x)) := by
      refine Multiset.map_congr rfl fun sb _ => by cases sb.1 <;> simp
    rw [this]; exact hncnt
  -- Compute loop boundary `boundary F x x = 0` to rule out multiplicity 2 in a single block!
  have hloop0 : boundary F x x = 0 := hBdry x x (Or.inl hxR)
  rcases hex_side true hpos_sum with ⟨A, hA, hAc2, hArest⟩ | ⟨A₁, A₂, hA12, hA1c, hA2c, hArest⟩
  · -- Positive side has one block `A` with `A.count x = 2`: then loop sum on `+` side is `+2`
    rcases hex_side false hneg_sum with ⟨B, hB, hBc2, hBrest⟩ | ⟨B₁, B₂, hB12, hB1c, hB2c, hBrest⟩
    · -- Both sides have one block with `count x = 2`: forces `A = B`, contradiction!
      exfalso
      have hpair : ({(true, A), (false, B)} : SignedFamily) ≤ F := by
        rw [Multiset.le_iff_count]
        intro sb
        by_cases h1 : sb = (true, A)
        · subst h1; simp; exact Multiset.count_pos.mpr hA
        · by_cases h2 : sb = (false, B)
          · subst h2; simp [h1]; exact Multiset.count_pos.mpr hB
          · simp [h1, h2]
      have hAB : A = B := by
        ext y
        by_cases hyx : y = x
        · subst hyx; omega
        · have h0 : boundary F x y = 0 := hBdry x y (Or.inl hxR)
          have hrem0 : boundary (F - {(true, A), (false, B)}) x y = 0 := by
            unfold boundary
            refine multiset_map_sum_eq_zero fun sb hsb => ?_
            have hcx0 : sb.2.count x = 0 := by
              cases hs : sb.1
              · exact hBrest sb (Multiset.mem_of_le (multiset_sub_le_erase (by simp)) hsb) hs
              · exact hArest sb (Multiset.mem_of_le (multiset_sub_le_erase (by simp)) hsb) hs
            simp [ordPairCount, Ne.symm hyx, hcx0]
          rw [← add_tsub_cancel_of_le hpair, boundary_add, hrem0, add_zero, boundary_pair] at h0
          have h0' : 2 * (A.count y : ℤ) - 2 * (B.count y : ℤ) = 0 := by
            simp only [signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
              ordPairCount, Ne.symm hyx, hAc2, hBc2, Nat.cast_ofNat] at h0
            linarith
          omega
      exact hNoId ⟨A, hA, hAB ▸ hB⟩
    · -- Negative side has two blocks with `count x = 1`: loop boundary is `2 - 0 = 2 ≠ 0`!
      exfalso
      have hrem_loop : boundary (F.erase (true, A)) x x = 0 := by
        unfold boundary
        refine multiset_map_sum_eq_zero fun sb hsb => ?_
        cases hs : sb.1
        · -- Negative block has `count x ≤ 1`, so `ordPairCount sb.2 x x = 0`
          have hle1 : sb.2.count x ≤ 1 := by
            by_cases hmem : sb ∈ F - {(false, B₁), (false, B₂)}
            · exact (hBrest sb hmem hs) ▸ Nat.zero_le 1
            · have hle_sub : F.erase (true, A) ≤ F := Multiset.erase_le _ _
              have hsbF : sb ∈ F := Multiset.mem_of_le hle_sub hsb
              have hmem2 : sb ∈ ({(false, B₁), (false, B₂)} : SignedFamily) := by
                by_contra hnot
                apply hmem
                rw [Multiset.mem_sub]
                have hc0 : ({(false, B₁), (false, B₂)} : SignedFamily).count sb = 0 :=
                  Multiset.count_eq_zero.mpr hnot
                have hcf : 0 < F.count sb := Multiset.count_pos.mpr hsbF
                omega
              simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem2
              rcases hmem2 with rfl | rfl <;> dsimp only <;> omega
          have h0 : (sb.2.count x : ℤ) * ((sb.2.count x : ℤ) - 1) = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h | h <;> simp [h]
          simp [ordPairCount, h0]
        · have hcx0 := hArest sb hsb hs
          simp [ordPairCount, hcx0]
      have hsplit : F = {(true, A)} + F.erase (true, A) := by
        simpa using (Multiset.cons_erase hA).symm
      rw [hsplit, boundary_add, hrem_loop, add_zero] at hloop0
      simp only [boundary_singleton, signVal, ↓reduceIte, one_mul, ordPairCount, hAc2] at hloop0
      omega
  · rcases hex_side false hneg_sum with ⟨B, hB, hBc2, hBrest⟩ | ⟨B₁, B₂, hB12, hB1c, hB2c, hBrest⟩
    · -- Symmetric contradiction: loop boundary is `0 - 2 = -2 ≠ 0`!
      exfalso
      have hrem_loop : boundary (F.erase (false, B)) x x = 0 := by
        unfold boundary
        refine multiset_map_sum_eq_zero fun sb hsb => ?_
        cases hs : sb.1
        · have hcx0 := hBrest sb hsb hs
          simp [ordPairCount, hcx0]
        · have hle1 : sb.2.count x ≤ 1 := by
            by_cases hmem : sb ∈ F - {(true, A₁), (true, A₂)}
            · exact (hArest sb hmem hs) ▸ Nat.zero_le 1
            · have hsbF : sb ∈ F := Multiset.mem_of_le (Multiset.erase_le _ _) hsb
              have hmem2 : sb ∈ ({(true, A₁), (true, A₂)} : SignedFamily) := by
                by_contra hnot
                apply hmem
                rw [Multiset.mem_sub]
                have hc0 : ({(true, A₁), (true, A₂)} : SignedFamily).count sb = 0 :=
                  Multiset.count_eq_zero.mpr hnot
                have hcf : 0 < F.count sb := Multiset.count_pos.mpr hsbF
                omega
              simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem2
              rcases hmem2 with rfl | rfl <;> dsimp only <;> omega
          have h0 : (sb.2.count x : ℤ) * ((sb.2.count x : ℤ) - 1) = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h | h <;> simp [h]
          simp [ordPairCount, h0]
      have hsplit : F = {(false, B)} + F.erase (false, B) := by
        simpa using (Multiset.cons_erase hB).symm
      rw [hsplit, boundary_add, hrem_loop, add_zero] at hloop0
      simp only [boundary_singleton, signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        ordPairCount, hBc2] at hloop0
      omega
    · -- Both sides have two blocks with `count x = 1`!
      have hfour_le : ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) ≤ F := by
        have hdisj : Disjoint ({(true, A₁), (true, A₂)} : SignedFamily) {(false, B₁), (false, B₂)} := by
          rw [Multiset.disjoint_left]
          intro sb h1 h2
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp at h
        have heq : ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) =
            {(true, A₁), (true, A₂)} + {(false, B₁), (false, B₂)} := by
          ext sb; simp [Multiset.insert_eq_cons, Multiset.count_cons]; ring
        rw [heq]
        exact (Multiset.le_iff_count).mpr fun sb => by
          rw [Multiset.count_add]
          by_cases h1 : sb ∈ ({(true, A₁), (true, A₂)} : SignedFamily)
          · have h2 : sb ∉ ({(false, B₁), (false, B₂)} : SignedFamily) :=
              Multiset.disjoint_left.mp hdisj h1
            rw [Multiset.count_eq_zero.mpr h2, add_zero]
            exact Multiset.le_iff_count.mp hA12 sb
          · rw [Multiset.count_eq_zero.mpr h1, zero_add]
            exact Multiset.le_iff_count.mp hB12 sb
      have hrest0 : ∀ sb ∈ F - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}, sb.2.count x = 0 := by
        intro sb hsb
        have hle1 : ({(true, A₁), (true, A₂)} : SignedFamily) ≤ {(true, A₁), (true, A₂), (false, B₁), (false, B₂)} := by
          rw [Multiset.le_iff_count]; intro t
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
        have hle2 : ({(false, B₁), (false, B₂)} : SignedFamily) ≤ {(true, A₁), (true, A₂), (false, B₁), (false, B₂)} := by
          rw [Multiset.le_iff_count]; intro t
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
        have h1 : F - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)} ≤ F - {(true, A₁), (true, A₂)} :=
          multiset_sub_le_sub_left hle1
        have h2 : F - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)} ≤ F - {(false, B₁), (false, B₂)} :=
          multiset_sub_le_sub_left hle2
        cases hs : sb.1
        · exact hBrest sb (Multiset.mem_of_le h2 hsb) hs
        · exact hArest sb (Multiset.mem_of_le h1 hsb) hs
      have hnbr : (A₁ - {x}) + (A₂ - {x}) = (B₁ - {x}) + (B₂ - {x}) := by
        ext y
        by_cases hyx : y = x
        · subst hyx
          simp [Multiset.count_add, hA1c, hA2c, hB1c, hB2c]
        · have h0 : boundary F x y = 0 := hBdry x y (Or.inl hxR)
          have hrem0 : boundary (F - {(true, A₁), (true, A₂), (false, B₁), (false, B₂)}) x y = 0 := by
            unfold boundary
            refine multiset_map_sum_eq_zero fun sb hsb => ?_
            simp [ordPairCount, Ne.symm hyx, hrest0 sb hsb]
          rw [← add_tsub_cancel_of_le hfour_le, boundary_add, hrem0, add_zero, boundary_four] at h0
          have h0' : (A₁.count y : ℤ) + (A₂.count y : ℤ) - (B₁.count y : ℤ) - (B₂.count y : ℤ) = 0 := by
            simp only [signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
              ordPairCount, Ne.symm hyx, hA1c, hA2c, hB1c, hB2c, Nat.cast_one] at h0
            linarith
          simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_singleton,
            ite_eq_right_iff.mpr (fun h => absurd h hyx), Nat.sub_zero]
          omega
      exact ⟨A₁, A₂, B₁, B₂, hfour_le, hA1c, hA2c, hB1c, hB2c, hrest0, hnbr⟩

/-- If `x ∉ R` has `posCount F x = 2`, all twins in `F` have both apices in `R`, and `F = twinFamily T + F_res`
with `F_res` twin-free, then EITHER `x` has zero occurrences in `F_res` (and 2 slots in `T`)
OR all four blocks of `x` lie in `F_res` (so `x` has zero slots in `T`). -/
lemma mult_two_all_in_twins_or_all_in_res {q : ℕ} (hq : 2 ≤ q)
    {F F_res : SignedFamily} {T : Multiset (Multiset ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hF : IsUniform q F) (hNoId : ¬ HasIdenticalOpp F) (hBdry : BdrySupp F R)
    (hDecomp : F = twinFamily T + F_res)
    (hTap : ∀ t ∈ T, t.2.1 ∈ R ∧ t.2.2 ∈ R ∧ t.2.1 ≠ t.2.2)
    (hResNoTw : ∀ W a b, ¬ HasTwinWith F_res W a b)
    {x : ℕ} (hxR : x ∉ R) (hcnt : posCount F x = 2) :
    (∀ sb ∈ F_res, x ∉ sb.2) ∨
    (∃ A₁ A₂ B₁ B₂ : Multiset ℕ,
      ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) ≤ F_res ∧
      A₁.count x = 1 ∧ A₂.count x = 1 ∧ B₁.count x = 1 ∧ B₂.count x = 1 ∧
      (A₁ - {x}) + (A₂ - {x}) = (B₁ - {x}) + (B₂ - {x})) := by
  obtain ⟨A₁, A₂, B₁, B₂, h4le, hA1c, hA2c, hB1c, hB2c, hrest0, hnbr⟩ :=
    mult_two_nonroot_blocks hq hF hNoId hBdry hxR hcnt
  -- Every twin `(W, a, b) ∈ T` has `a, b ∈ R`, so `x ∈ W + {a}` iff `x ∈ W` iff `x ∈ W + {b}`,
  -- and `(W + {a}).count x = W.count x = (W + {b}).count x`.
  have htw_cnt : ∀ t ∈ T, (t.1 + {t.2.1}).count x = t.1.count x ∧
      (t.1 + {t.2.2}).count x = t.1.count x := by
    intro t ht
    have ha : t.2.1 ≠ x := fun h => hxR (h ▸ (hTap t ht).1)
    have hb : t.2.2 ≠ x := fun h => hxR (h ▸ (hTap t ht).2.1)
    simp [Multiset.count_add, Ne.symm ha, Ne.symm hb]
  -- Count how many times `x` appears in `T` (as slots in `t.1`)
  have hpos_T : posCount (twinFamily T) x = (T.map (fun t => t.1.count x)).sum := by
    clear hDecomp h4le hrest0 hnbr hcnt
    induction T using Multiset.induction_on with
    | empty => simp [twinFamily, posCount]
    | cons t T ih =>
      have h1 := htw_cnt t (Multiset.mem_cons_self _ _)
      have h2 : ∀ u ∈ T, (u.1 + {u.2.1}).count x = u.1.count x ∧
          (u.1 + {u.2.2}).count x = u.1.count x := fun u hu => htw_cnt u (Multiset.mem_cons_of_mem hu)
      have h3 : ∀ u ∈ T, u.2.1 ∈ R ∧ u.2.2 ∈ R ∧ u.2.1 ≠ u.2.2 :=
        fun u hu => hTap u (Multiset.mem_cons_of_mem hu)
      have htf : twinFamily (t ::ₘ T) = twinPairBlocks t.1 t.2.1 t.2.2 + twinFamily T := by
        simp [twinFamily]
      rw [htf, posCount_add, ih h3 h2]
      simp [twinPairBlocks, posCount, h1.1]
  have hneg_T : negCount (twinFamily T) x = (T.map (fun t => t.1.count x)).sum := by
    clear hDecomp h4le hrest0 hnbr hcnt hpos_T
    induction T using Multiset.induction_on with
    | empty => simp [twinFamily, negCount]
    | cons t T ih =>
      have h1 := htw_cnt t (Multiset.mem_cons_self _ _)
      have h2 : ∀ u ∈ T, (u.1 + {u.2.1}).count x = u.1.count x ∧
          (u.1 + {u.2.2}).count x = u.1.count x := fun u hu => htw_cnt u (Multiset.mem_cons_of_mem hu)
      have h3 : ∀ u ∈ T, u.2.1 ∈ R ∧ u.2.2 ∈ R ∧ u.2.1 ≠ u.2.2 :=
        fun u hu => hTap u (Multiset.mem_cons_of_mem hu)
      have htf : twinFamily (t ::ₘ T) = twinPairBlocks t.1 t.2.1 t.2.2 + twinFamily T := by
        simp [twinFamily]
      rw [htf, negCount_add, ih h3 h2]
      simp [twinPairBlocks, negCount, h1.2]
  have hpos_split : posCount (twinFamily T) x + posCount F_res x = 2 := by
    rw [← posCount_add, ← hDecomp, hcnt]
  have hneg_split : negCount (twinFamily T) x + negCount F_res x = 2 := by
    have hnc := nonroot_posCount_eq_negCount hq hF hBdry hxR
    rw [← negCount_add, ← hDecomp]; omega
  -- Case split on `k := (T.map (fun t => t.1.count x)).sum ∈ {0, 1, 2}`
  have hk_le : (T.map (fun t => t.1.count x)).sum ≤ 2 := by omega
  by_cases hk2 : (T.map (fun t => t.1.count x)).sum = 2
  · -- All occurrences of `x` are in `twinFamily T`, so none in `F_res`!
    left
    have hp0 : posCount F_res x = 0 := by omega
    have hn0 : negCount F_res x = 0 := by omega
    intro sb hsb hxsb
    have hc : 0 < sb.2.count x := Multiset.count_pos.mpr hxsb
    cases hs : sb.1
    · have hle := Multiset.le_sum_of_mem
        (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
          sb.2.count x ∈ F_res.map (fun t => if t.1 then 0 else t.2.count x))
      change _ ≤ negCount F_res x at hle
      omega
    · have hle := Multiset.le_sum_of_mem
        (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
          sb.2.count x ∈ F_res.map (fun t => if t.1 then t.2.count x else 0))
      change _ ≤ posCount F_res x at hle
      omega
  · by_cases hk1 : (T.map (fun t => t.1.count x)).sum = 1
    · -- Impossible! The remaining two blocks in `F_res` would form a twin pair, contradicting `hResNoTw`!
      exfalso
      -- Find the unique twin `t ∈ T` with `t.1.count x = 1`
      have hex_t : ∃ t ∈ T, t.1.count x = 1 := by
        by_contra hall; push Not at hall
        have h0 : (T.map (fun t => t.1.count x)).sum = 0 := by
          rw [Multiset.sum_eq_zero_iff]
          intro k hk; rcases Multiset.mem_map.mp hk with ⟨t, ht, rfl⟩
          have hle1 : t.1.count x ≤ 1 := by
            have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun u : Multiset ℕ × ℕ × ℕ => u.1.count x) ht)
            omega
          have hne1 := hall t ht
          omega
        omega
      rcases hex_t with ⟨⟨W, a, b⟩, htT, hWx1⟩
      have hab : a ≠ b := (hTap _ htT).2.2
      have hxa : x ≠ a := fun h => hxR (h ▸ (hTap _ htT).1)
      have hxb : x ≠ b := fun h => hxR (h ▸ (hTap _ htT).2.1)
      -- Also `posCount F_res x = 1` and `negCount F_res x = 1`, so there exist `(true, C)` and `(false, D)` in `F_res`
      -- with `C.count x = 1`, `D.count x = 1`
      have hp1 : posCount F_res x = 1 := by omega
      have hn1 : negCount F_res x = 1 := by omega
      have hexC : ∃ C : Multiset ℕ, (true, C) ∈ F_res ∧ C.count x = 1 := by
        by_contra hall; push Not at hall
        have h0 : posCount F_res x = 0 := by
          unfold posCount; rw [Multiset.sum_eq_zero_iff]
          intro k hk; rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
          split_ifs with hs
          · have hle1 : sb.2.count x ≤ 1 := by
              have := Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
                sb.2.count x ∈ F_res.map (fun t => if t.1 then t.2.count x else 0))
              change _ ≤ posCount F_res x at this; omega
            have hne1 : sb.2.count x ≠ 1 := fun h => hall sb.2 (by rcases sb with ⟨s, B⟩; cases hs; exact hsb) h
            omega
          · rfl
        omega
      have hexD : ∃ D : Multiset ℕ, (false, D) ∈ F_res ∧ D.count x = 1 := by
        by_contra hall; push Not at hall
        have h0 : negCount F_res x = 0 := by
          unfold negCount; rw [Multiset.sum_eq_zero_iff]
          intro k hk; rcases Multiset.mem_map.mp hk with ⟨sb, hsb, rfl⟩
          split_ifs with hs
          · rfl
          · have hle1 : sb.2.count x ≤ 1 := by
              have := Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
                sb.2.count x ∈ F_res.map (fun t => if t.1 then 0 else t.2.count x))
              change _ ≤ negCount F_res x at this; omega
            have hne1 : sb.2.count x ≠ 1 := fun h =>
              hall sb.2 (by rcases sb with ⟨s, B⟩; cases Bool.eq_false_iff.mpr hs; exact hsb) h
            omega
        omega
      rcases hexC with ⟨C, hC, hCx⟩
      rcases hexD with ⟨D, hD, hDx⟩
      -- Show `((W + {a}) - {x}) + (C - {x}) = ((W + {b}) - {x}) + (D - {x})`, hence `C + {a} = D + {b}`!
      have hpair_T : twinPairBlocks W a b ≤ twinFamily T := by
        rw [← Multiset.cons_erase htT]
        simp [twinFamily]
      have hfour_le' : ({(true, W + {a}), (true, C), (false, W + {b}), (false, D)} : SignedFamily) ≤ F := by
        have hCD : ({(true, C), (false, D)} : SignedFamily) ≤ F_res := by
          rw [Multiset.le_iff_count]
          intro sb
          by_cases h1 : sb = (true, C)
          · subst h1; simp; exact Multiset.count_pos.mpr hC
          · by_cases h2 : sb = (false, D)
            · subst h2; simp [h1]; exact Multiset.count_pos.mpr hD
            · simp [h1, h2]
        have hadd := add_le_add hpair_T hCD
        rw [← hDecomp] at hadd
        have hreord : ({(true, W + {a}), (true, C), (false, W + {b}), (false, D)} : SignedFamily) =
            twinPairBlocks W a b + {(true, C), (false, D)} := by
          simp only [twinPairBlocks]
          ext sb
          simp [Multiset.count_cons]; ring
        rwa [hreord]
      -- Remaining blocks of `F` have `count x = 0`!
      have hrem_x0 : ∀ sb ∈ F - {(true, W + {a}), (true, C), (false, W + {b}), (false, D)},
          sb.2.count x = 0 := by
        have hWa_x : (W + {a}).count x = 1 := by
          simp [Multiset.count_add, hxa, hWx1]
        have hWb_x : (W + {b}).count x = 1 := by
          simp [Multiset.count_add, hxb, hWx1]
        have hp_rem : posCount (F - {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}) x = 0 := by
          have h := posCount_add {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}
            (F - {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}) x
          rw [add_tsub_cancel_of_le hfour_le', hcnt] at h
          have h4p : posCount {(true, W + {a}), (true, C), (false, W + {b}), (false, D)} x = 2 := by
            simp [posCount, hWa_x, hCx]
          omega
        have hn_rem : negCount (F - {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}) x = 0 := by
          have h := negCount_add {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}
            (F - {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}) x
          have hnc := nonroot_posCount_eq_negCount hq hF hBdry hxR
          rw [add_tsub_cancel_of_le hfour_le'] at h
          have h4n : negCount {(true, W + {a}), (true, C), (false, W + {b}), (false, D)} x = 2 := by
            simp [negCount, hWb_x, hDx]
          omega
        intro sb hsb
        cases hs : sb.1
        · have hle := Multiset.le_sum_of_mem
            (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
              sb.2.count x ∈ (F - {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}).map
                (fun t => if t.1 then 0 else t.2.count x))
          change _ ≤ negCount _ x at hle; omega
        · have hle := Multiset.le_sum_of_mem
            (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
              sb.2.count x ∈ (F - {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}).map
                (fun t => if t.1 then t.2.count x else 0))
          change _ ≤ posCount _ x at hle; omega
      -- Now `boundary F x y = 0` for all `y ≠ x` gives `C + {a} = D + {b}`!
      have hCD_eq : C + {a} = D + {b} := by
        ext y
        by_cases hyx : y = x
        · subst hyx
          simp [Multiset.count_add, hxa, hxb, hCx, hDx]
        · have h0 : boundary F x y = 0 := hBdry x y (Or.inl hxR)
          have hrem0 : boundary (F - {(true, W + {a}), (true, C), (false, W + {b}), (false, D)}) x y = 0 := by
            unfold boundary
            refine multiset_map_sum_eq_zero fun sb hsb => ?_
            simp [ordPairCount, Ne.symm hyx, hrem_x0 sb hsb]
          rw [← add_tsub_cancel_of_le hfour_le', boundary_add, hrem0, add_zero, boundary_four] at h0
          have hWa_x : (W + {a}).count x = 1 := by
            simp [Multiset.count_add, hxa, hWx1]
          have hWb_x : (W + {b}).count x = 1 := by
            simp [Multiset.count_add, hxb, hWx1]
          have h0' : ((W + {a}).count y : ℤ) + (C.count y : ℤ) - ((W + {b}).count y : ℤ) - (D.count y : ℤ) = 0 := by
            simp only [signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
              ordPairCount, Ne.symm hyx, hWa_x, hWb_x, hCx, hDx, Nat.cast_one] at h0
            linarith
          simp only [Multiset.count_add, Multiset.count_singleton] at h0' ⊢
          omega
      -- Therefore `b ∈ C`, `a ∈ D`, and `W' = C - {b} = D - {a}` gives twins `(true, W'+{b}), (false, W'+{a})` in `F_res`!
      have hbC : b ∈ C := by
        have h1 := congrArg (fun M => M.count b) hCD_eq
        simp only [Multiset.count_add, Multiset.count_singleton, ↓reduceIte,
          ite_eq_right_iff.mpr (fun h : b = a => absurd h.symm hab)] at h1
        exact Multiset.count_pos.mp (by omega)
      have haD : a ∈ D := by
        have h1 := congrArg (fun M => M.count a) hCD_eq
        simp only [Multiset.count_add, Multiset.count_singleton, ↓reduceIte,
          ite_eq_right_iff.mpr (fun h : a = b => absurd h hab)] at h1
        exact Multiset.count_pos.mp (by omega)
      let W' := C - {b}
      have hC_eq : C = W' + {b} := (add_tsub_cancel_of_le (Multiset.singleton_le.mpr hbC)).symm.trans (add_comm _ _)
      have hD_eq : D = W' + {a} := by
        apply add_right_cancel (b := ({b} : Multiset ℕ))
        rw [← hCD_eq, hC_eq, add_right_comm]
      exact hResNoTw W' b a ⟨Ne.symm hab, hC_eq ▸ hC, hD_eq ▸ hD⟩
    · -- `k = 0`: all four blocks of `x` lie in `F_res`!
      right
      have hk0 : (T.map (fun t => t.1.count x)).sum = 0 := by omega
      have hT_zero : ∀ sb ∈ twinFamily T, sb.2.count x = 0 := by
        have hpT0 : posCount (twinFamily T) x = 0 := by omega
        have hnT0 : negCount (twinFamily T) x = 0 := by omega
        intro sb hsb
        cases hs : sb.1
        · have hle := Multiset.le_sum_of_mem
            (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
              sb.2.count x ∈ (twinFamily T).map (fun t => if t.1 then 0 else t.2.count x))
          change _ ≤ negCount (twinFamily T) x at hle; omega
        · have hle := Multiset.le_sum_of_mem
            (Multiset.mem_map.mpr ⟨sb, hsb, by simp [hs]⟩ :
              sb.2.count x ∈ (twinFamily T).map (fun t => if t.1 then t.2.count x else 0))
          change _ ≤ posCount (twinFamily T) x at hle; omega
      have h4_res : ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily) ≤ F_res := by
        rw [Multiset.le_iff_count]
        intro sb
        have hleF := Multiset.le_iff_count.mp h4le sb
        rw [hDecomp, Multiset.count_add] at hleF
        by_cases hmem : sb ∈ ({(true, A₁), (true, A₂), (false, B₁), (false, B₂)} : SignedFamily)
        · have hnotT : sb ∉ twinFamily T := by
            intro hsbT
            have hc0 := hT_zero sb hsbT
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl <;> dsimp only at hc0 <;> omega
          rw [Multiset.count_eq_zero.mpr hnotT, zero_add] at hleF
          exact hleF
        · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
      exact ⟨A₁, A₂, B₁, B₂, h4_res, hA1c, hA2c, hB1c, hB2c, hnbr⟩

/-- Core intersection lower bound at a low vertex `x`:
if `A₁' + A₂' = B₁' + B₂'`, then `A₁'.card ≤ (A₁' ∩ B₁').card + (A₁' ∩ B₂').card`,
and if equality holds then `(A₁' ∩ B₁') + (A₁' ∩ B₂') = A₁'`. -/
lemma low_inter_sum_ge {A₁' A₂' B₁' B₂' : Multiset ℕ}
    (hsum : A₁' + A₂' = B₁' + B₂') :
    A₁' - B₁' ≤ A₁' ∩ B₂' ∧
    A₁'.card ≤ (A₁' ∩ B₁').card + (A₁' ∩ B₂').card := by
  have hsub : A₁' - B₁' ≤ A₁' ∩ B₂' := by
    rw [Multiset.le_iff_count]
    intro y
    have hy := congrArg (fun M => M.count y) hsum
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter] at hy ⊢
    omega
  have hcard_eq : (A₁' ∩ B₁').card + (A₁' - B₁').card = A₁'.card := by
    have hsplit : (A₁' ∩ B₁') + (A₁' - B₁') = A₁' := by
      ext y
      simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
      omega
    rw [← Multiset.card_add, hsplit]
  exact ⟨hsub, by have := Multiset.card_le_card hsub; omega⟩

/-! ### Bridge from Simple Closed `K_q`-Trades to Minimal Closed Multiset Families -/

/-- Convert a simple `Finset V` block to a `Multiset ℕ` via an embedding `emb : V → ℕ`. -/
def finsetToBlock {V : Type*} (emb : V → ℕ) (Q : Finset V) : Multiset ℕ :=
  Q.val.map emb

/-- Convert a simple closed `K_q`-trade `(T₁, T₂)` to a signed multiset family on `ℕ`. -/
def simpleTradeToFamily {V : Type*} (emb : V → ℕ) (T₁ T₂ : Finset (Finset V)) : SignedFamily :=
  T₁.val.map (fun Q => (true, finsetToBlock emb Q)) +
  T₂.val.map (fun Q => (false, finsetToBlock emb Q))

/-- For an injective map `emb : V → ℕ`, `ordPairCount (finsetToBlock emb Q) (emb x) (emb y)` is `1`
iff `{x, y} ∈ cliqueEdges Q`, and `0` otherwise. -/
lemma ordPairCount_finsetToBlock {V : Type*} [DecidableEq V] {emb : V → ℕ}
    (hinj : Function.Injective emb) (Q : Finset V) (u v : ℕ) :
    ordPairCount (finsetToBlock emb Q) u v =
      if ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v then 1 else 0 := by
  have hcnt : ∀ w : ℕ, (finsetToBlock emb Q).count w = if ∃ x ∈ Q, emb x = w then 1 else 0 := by
    intro w
    have hnodup : (finsetToBlock emb Q).Nodup := Q.nodup.map hinj
    by_cases hw : w ∈ finsetToBlock emb Q
    · have hex : ∃ x ∈ Q, emb x = w := by
        rcases Multiset.mem_map.mp hw with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      simp only [hex, ↓reduceIte]
      exact Multiset.nodup_iff_count_eq_one.mp hnodup w hw
    · have hnex : ¬ ∃ x ∈ Q, emb x = w := by
        rintro ⟨x, hx, rfl⟩
        exact hw (Multiset.mem_map_of_mem emb hx)
      simp only [hnex, ↓reduceIte]
      exact Multiset.count_eq_zero.mpr hw
  unfold ordPairCount
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, hcnt u]
    have hnex : ¬ ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = u := by
      rintro ⟨x, _, y, _, hxy, hx, hy⟩
      exact hxy (hinj (hx.trans hy.symm))
    simp only [hnex, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [huv, ↓reduceIte, hcnt u, hcnt v]
    by_cases hex : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v
    · rcases hex with ⟨x, hxQ, y, hyQ, hxy, rfl, rfl⟩
      have h1 : ∃ z ∈ Q, emb z = emb x := ⟨x, hxQ, rfl⟩
      have h2 : ∃ z ∈ Q, emb z = emb y := ⟨y, hyQ, rfl⟩
      have h3 : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ emb a = emb x ∧ emb b = emb y := ⟨x, hxQ, y, hyQ, hxy, rfl, rfl⟩
      simp only [h1, h2, h3, ↓reduceIte]
      norm_num
    · simp only [hex, ↓reduceIte]
      by_cases hu : ∃ x ∈ Q, emb x = u
      · by_cases hv : ∃ y ∈ Q, emb y = v
        · rcases hu with ⟨x, hxQ, rfl⟩
          rcases hv with ⟨y, hyQ, rfl⟩
          have hxy : x ≠ y := fun h => huv (congrArg emb h)
          exact absurd ⟨x, hxQ, y, hyQ, hxy, rfl, rfl⟩ hex
        · simp [hu, hv]
      · simp [hu]

/-- An edge-connected simple closed `K_q`-trade `(T₁, T₂)` on `E` (with `q ≥ 2`) maps via any
injective `emb : V → ℕ` to a uniform minimal closed multiset family of cardinality `2 * T₁.card > 2`
using `|vertsOf E|` symbols. -/
theorem simpleTrade_to_minimalClosed {V : Type*} [DecidableEq V]
    {q : ℕ} (hq : 2 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    {emb : V → ℕ} (hinj : Function.Injective emb) :
    let F := simpleTradeToFamily emb T₁ T₂
    IsUniform q F ∧
    IsMinimalClosed F ∧
    F.card = 2 * T₁.card ∧
    2 < F.card ∧
    (usedVerts F).card = (vertsOf E).card := by
  classical
  let F := simpleTradeToFamily emb T₁ T₂
  have hUnif : IsUniform q F := by
    intro sb hsb
    simp only [F, simpleTradeToFamily, Multiset.mem_add, Multiset.mem_map] at hsb
    rcases hsb with ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩
    · simpa [finsetToBlock] using hT₁.1 Q hQ
    · simpa [finsetToBlock] using hT₂.1 Q hQ
  have hcard_eq : T₁.card = T₂.card := by
    have h1 := card_edges_of_decomp hT₁
    have h2 := card_edges_of_decomp hT₂
    have hpos : 0 < q.choose 2 := Nat.choose_pos hq
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.symm.trans h2)
  have hFcard : F.card = 2 * T₁.card := by
    simp only [F, simpleTradeToFamily, Multiset.card_add, Multiset.card_map, Finset.card_val]
    omega
  -- Helper: boundary of any subfamilies `S₁ ⊆ T₁`, `S₂ ⊆ T₂` at `(emb x, emb y)`
  have hbdry_sub : ∀ (S₁ S₂ : Finset (Finset V)), S₁ ⊆ T₁ → S₂ ⊆ T₂ →
      ∀ u v : ℕ, boundary (simpleTradeToFamily emb S₁ S₂) u v =
        ((S₁.filter (fun Q => ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v)).card : ℤ) -
        ((S₂.filter (fun Q => ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v)).card : ℤ) := by
    intro S₁ S₂ _ _ u v
    simp only [simpleTradeToFamily, boundary_add]
    have hsum1 : boundary (S₁.val.map (fun Q => (true, finsetToBlock emb Q))) u v =
        ((S₁.filter (fun Q => ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v)).card : ℤ) := by
      unfold boundary
      rw [Multiset.map_map]
      have h1 : (S₁.val.map ((fun sb => signVal sb.1 * ordPairCount sb.2 u v) ∘
          (fun Q => (true, finsetToBlock emb Q)))).sum =
          ∑ Q ∈ S₁, (if ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v then (1 : ℤ) else 0) := by
        rw [Finset.sum_eq_multiset_sum]
        congr 1
        refine Multiset.map_congr rfl fun Q _ => ?_
        simp [signVal, ordPairCount_finsetToBlock hinj]
      rw [h1, Finset.sum_boole]
    have hsum2 : boundary (S₂.val.map (fun Q => (false, finsetToBlock emb Q))) u v =
        -((S₂.filter (fun Q => ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v)).card : ℤ) := by
      unfold boundary
      rw [Multiset.map_map]
      have h1 : (S₂.val.map ((fun sb => signVal sb.1 * ordPairCount sb.2 u v) ∘
          (fun Q => (false, finsetToBlock emb Q)))).sum =
          ∑ Q ∈ S₂, -(if ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v then (1 : ℤ) else 0) := by
        rw [Finset.sum_eq_multiset_sum]
        congr 1
        refine Multiset.map_congr rfl fun Q _ => ?_
        simp [signVal, ordPairCount_finsetToBlock hinj]
      rw [h1, Finset.sum_neg_distrib, Finset.sum_boole]
    rw [hsum1, hsum2]; ring
  -- Closedness of `F`
  have hClosed : IsClosed F := by
    intro u v
    rw [hbdry_sub T₁ T₂ Subset.rfl Subset.rfl u v]
    have hcard_filt : ∀ (B : Finset (Finset V)), IsKqDecomp q E B →
        (B.filter (fun Q => ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ emb x = u ∧ emb y = v)).card =
        if ∃ x y : V, x ≠ y ∧ emb x = u ∧ emb y = v ∧ ({x, y} : Finset V) ∈ E then 1 else 0 := by
      intro B hB
      by_cases hex : ∃ x y : V, x ≠ y ∧ emb x = u ∧ emb y = v ∧ ({x, y} : Finset V) ∈ E
      · rcases hex with ⟨x, y, hxy, rfl, rfl, heE⟩
        have hpos_ex : ∃ a b : V, a ≠ b ∧ emb a = emb x ∧ emb b = emb y ∧ ({a, b} : Finset V) ∈ E :=
          ⟨x, y, hxy, rfl, rfl, heE⟩
        simp only [hpos_ex, ↓reduceIte]
        obtain ⟨Q₀, ⟨hQ₀B, heQ₀⟩, hQ₀uniq⟩ := unique_clique_of_mem_edges hB heE
        have hfeq : B.filter (fun Q => ∃ x' ∈ Q, ∃ y' ∈ Q, x' ≠ y' ∧ emb x' = emb x ∧ emb y' = emb y) = {Q₀} := by
          ext Q
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hQB, x', hx'Q, y', hy'Q, hne', hx', hy'⟩
            have hx_eq : x' = x := hinj hx'
            have hy_eq : y' = y := hinj hy'
            subst hx_eq hy_eq
            exact hQ₀uniq Q ⟨hQB, pair_mem_cliqueEdges_iff.mpr ⟨hx'Q, hy'Q, hxy⟩⟩
          · rintro rfl
            rcases pair_mem_cliqueEdges_iff.mp heQ₀ with ⟨hxQ₀, hyQ₀, _⟩
            exact ⟨hQ₀B, x, hxQ₀, y, hyQ₀, hxy, rfl, rfl⟩
        rw [hfeq]; simp
      · simp only [hex, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro Q hQB hcond
        rcases hcond with ⟨x, hxQ, y, hyQ, hxy, rfl, rfl⟩
        have heE : ({x, y} : Finset V) ∈ E := by
          rw [← hB.2.1, Finset.mem_biUnion]
          exact ⟨Q, hQB, pair_mem_cliqueEdges_iff.mpr ⟨hxQ, hyQ, hxy⟩⟩
        exact hex ⟨x, y, hxy, rfl, rfl, heE⟩
    rw [hcard_filt T₁ hT₁, hcard_filt T₂ hT₂, sub_self]
  -- Minimality of `F` (from `closedTrade_minimal_iff_edgeConnected`!)
  have hMin : IsMinimalClosed F := by
    refine ⟨Multiset.card_pos.mp (by rw [hFcard]; have := hne.card_pos; omega), hClosed, ?_⟩
    intro G hGF hGne hGc
    -- Every element of `F` has multiplicity 1 (since `finsetToBlock emb` is injective on `Finset V`)
    have hinjBlk : Function.Injective (finsetToBlock emb) := by
      intro Q₁ Q₂ heq
      ext x
      have h1 := congrArg (fun M => emb x ∈ M) heq
      simp only [finsetToBlock, Multiset.mem_map, Finset.mem_val] at h1
      constructor
      · intro hx1
        rcases h1.mp ⟨x, hx1, rfl⟩ with ⟨y, hy2, hyx⟩
        exact (hinj hyx) ▸ hy2
      · intro hx2
        rcases h1.mpr ⟨x, hx2, rfl⟩ with ⟨y, hy1, hyx⟩
        exact (hinj hyx) ▸ hy1
    have hF_nodup : F.Nodup := by
      rw [show F = T₁.val.map (fun Q => (true, finsetToBlock emb Q)) +
          T₂.val.map (fun Q => (false, finsetToBlock emb Q)) from rfl]
      rw [Multiset.nodup_add]
      refine ⟨T₁.nodup.map (fun _ _ h => hinjBlk (Prod.mk.inj h).2),
        T₂.nodup.map (fun _ _ h => hinjBlk (Prod.mk.inj h).2), ?_⟩
      rw [Multiset.disjoint_left]
      intro sb h1 h2
      rcases Multiset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Multiset.mem_map.mp h2 with ⟨_, _, h⟩
      simp at h
    -- Extract subfamilies `S₁ ⊆ T₁` and `S₂ ⊆ T₂` corresponding to `G`
    let S₁ : Finset (Finset V) := T₁.filter (fun Q => (true, finsetToBlock emb Q) ∈ G)
    let S₂ : Finset (Finset V) := T₂.filter (fun Q => (false, finsetToBlock emb Q) ∈ G)
    have hG_eq : G = simpleTradeToFamily emb S₁ S₂ := by
      have hG_nodup : G.Nodup := Multiset.nodup_of_le hGF hF_nodup
      have hRHS_nodup : (simpleTradeToFamily emb S₁ S₂).Nodup := by
        refine Multiset.nodup_of_le ?_ hF_nodup
        exact add_le_add (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ T₁)))
          (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ T₂)))
      rw [Multiset.ext]
      intro sb
      have hiff : sb ∈ G ↔ sb ∈ simpleTradeToFamily emb S₁ S₂ := by
        constructor
        · intro hsbG
          have hsbF := Multiset.mem_of_le hGF hsbG
          simp only [F, simpleTradeToFamily, Multiset.mem_add, Multiset.mem_map, Finset.mem_val] at hsbF ⊢
          rcases hsbF with ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩
          · left; exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, hsbG⟩, rfl⟩
          · right; exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, hsbG⟩, rfl⟩
        · intro hsbR
          simp only [simpleTradeToFamily, Multiset.mem_add, Multiset.mem_map, Finset.mem_val] at hsbR
          rcases hsbR with ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩
          · exact (Finset.mem_filter.mp hQ).2
          · exact (Finset.mem_filter.mp hQ).2
      by_cases hmem : sb ∈ G
      · rw [Multiset.nodup_iff_count_eq_one.mp hG_nodup sb hmem,
            Multiset.nodup_iff_count_eq_one.mp hRHS_nodup sb (hiff.mp hmem)]
      · rw [Multiset.count_eq_zero.mpr hmem,
            Multiset.count_eq_zero.mpr (fun h => hmem (hiff.mpr h))]
    -- Show `S₁.biUnion cliqueEdges = S₂.biUnion cliqueEdges`
    have hE_eq : S₁.biUnion cliqueEdges = S₂.biUnion cliqueEdges := by
      ext e
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨Q₁, hQ₁S, heQ₁⟩
        have hQ₁T := (Finset.mem_filter.mp hQ₁S).1
        obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp heQ₁).2
        rcases pair_mem_cliqueEdges_iff.mp heQ₁ with ⟨hxQ₁, hyQ₁, _⟩
        have h0 := hGc (emb x) (emb y)
        rw [hG_eq, hbdry_sub S₁ S₂ (Finset.filter_subset _ _) (Finset.filter_subset _ _)] at h0
        have hpos1 : 0 < (S₁.filter (fun Q => ∃ x' ∈ Q, ∃ y' ∈ Q, x' ≠ y' ∧ emb x' = emb x ∧ emb y' = emb y)).card :=
          Finset.card_pos.mpr ⟨Q₁, Finset.mem_filter.mpr ⟨hQ₁S, x, hxQ₁, y, hyQ₁, hxy, rfl, rfl⟩⟩
        have hpos2 : 0 < (S₂.filter (fun Q => ∃ x' ∈ Q, ∃ y' ∈ Q, x' ≠ y' ∧ emb x' = emb x ∧ emb y' = emb y)).card := by
          omega
        obtain ⟨Q₂, hQ₂⟩ := Finset.card_pos.mp hpos2
        rcases Finset.mem_filter.mp hQ₂ with ⟨hQ₂S, x', hx'Q₂, y', hy'Q₂, _, hx', hy'⟩
        have hx_eq : x' = x := hinj hx'
        have hy_eq : y' = y := hinj hy'
        subst hx_eq hy_eq
        exact ⟨Q₂, hQ₂S, pair_mem_cliqueEdges_iff.mpr ⟨hx'Q₂, hy'Q₂, hxy⟩⟩
      · rintro ⟨Q₂, hQ₂S, heQ₂⟩
        obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp heQ₂).2
        rcases pair_mem_cliqueEdges_iff.mp heQ₂ with ⟨hxQ₂, hyQ₂, _⟩
        have h0 := hGc (emb x) (emb y)
        rw [hG_eq, hbdry_sub S₁ S₂ (Finset.filter_subset _ _) (Finset.filter_subset _ _)] at h0
        have hpos2 : 0 < (S₂.filter (fun Q => ∃ x' ∈ Q, ∃ y' ∈ Q, x' ≠ y' ∧ emb x' = emb x ∧ emb y' = emb y)).card :=
          Finset.card_pos.mpr ⟨Q₂, Finset.mem_filter.mpr ⟨hQ₂S, x, hxQ₂, y, hyQ₂, hxy, rfl, rfl⟩⟩
        have hpos1 : 0 < (S₁.filter (fun Q => ∃ x' ∈ Q, ∃ y' ∈ Q, x' ≠ y' ∧ emb x' = emb x ∧ emb y' = emb y)).card := by
          omega
        obtain ⟨Q₁, hQ₁⟩ := Finset.card_pos.mp hpos1
        rcases Finset.mem_filter.mp hQ₁ with ⟨hQ₁S, x', hx'Q₁, y', hy'Q₁, _, hx', hy'⟩
        have hx_eq : x' = x := hinj hx'
        have hy_eq : y' = y := hinj hy'
        subst hx_eq hy_eq
        exact ⟨Q₁, hQ₁S, pair_mem_cliqueEdges_iff.mpr ⟨hx'Q₁, hy'Q₁, hxy⟩⟩
    have hS₁_decomp : IsKqDecomp q (S₁.biUnion cliqueEdges) S₁ :=
      ⟨fun Q hQ => hT₁.1 Q (Finset.filter_subset _ _ hQ), rfl,
       fun Q₁ h₁ Q₂ h₂ hne => hT₁.2.2 Q₁ (Finset.filter_subset _ _ h₁) Q₂ (Finset.filter_subset _ _ h₂) hne⟩
    have hS₂_decomp : IsKqDecomp q (S₁.biUnion cliqueEdges) S₂ :=
      ⟨fun Q hQ => hT₂.1 Q (Finset.filter_subset _ _ hQ), hE_eq.symm,
       fun Q₁ h₁ Q₂ h₂ hne => hT₂.2.2 Q₁ (Finset.filter_subset _ _ h₁) Q₂ (Finset.filter_subset _ _ h₂) hne⟩
    have hS₁ne : S₁.Nonempty := by
      have hS12 : S₁.card = S₂.card := by
        have h1 := card_edges_of_decomp hS₁_decomp
        have h2 := card_edges_of_decomp hS₂_decomp
        exact Nat.eq_of_mul_eq_mul_right (Nat.choose_pos hq) (h1.symm.trans h2)
      have hGpos : 0 < G.card := Multiset.card_pos.mpr hGne
      rw [hG_eq] at hGpos
      simp only [simpleTradeToFamily, Multiset.card_add, Multiset.card_map, Finset.card_val] at hGpos
      exact Finset.card_pos.mp (by omega)
    have hS₁_eq_T₁ : S₁ = T₁ := by
      by_contra hneT
      have hss : S₁ ⊂ T₁ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hneT⟩
      have hnot := (closedTrade_minimal_iff_edgeConnected hq hT₁ hT₂ hdisjT hne).mp hconn
      exact hnot ⟨S₁, S₂, Finset.filter_subset _ _, Finset.filter_subset _ _, hS₁ne, hss,
        hS₁ne, Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjT,
        S₁.biUnion cliqueEdges, hS₁_decomp, hS₂_decomp⟩
    have hS₂_eq_T₂ : S₂ = T₂ := by
      have h1 := card_edges_of_decomp hS₁_decomp
      have h2 := card_edges_of_decomp hS₂_decomp
      have hsc : S₁.card = S₂.card :=
        Nat.eq_of_mul_eq_mul_right (Nat.choose_pos hq) (h1.symm.trans h2)
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [← hsc, hS₁_eq_T₁, hcard_eq])
    rw [hG_eq, hS₁_eq_T₁, hS₂_eq_T₂]
  -- `F.card > 2`: if `T₁.card = 1`, then `T₁ = {Q}`, `T₂ = {R}`, and `cliqueEdges Q = cliqueEdges R` forces `Q = R`!
  have hgt2 : 2 < F.card := by
    rw [hFcard]
    by_contra hle
    have h1 : T₁.card = 1 := by have := hne.card_pos; omega
    have h2 : T₂.card = 1 := by omega
    obtain ⟨Q₁, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨Q₂, rfl⟩ := Finset.card_eq_one.mp h2
    have hE1 : cliqueEdges Q₁ = E := by simpa using hT₁.2.1
    have hE2 : cliqueEdges Q₂ = E := by simpa using hT₂.2.1
    have hQ12 : Q₁ = Q₂ := by
      ext v
      have hQ1c : Q₁.card = q := hT₁.1 Q₁ (by simp)
      have hQ2c : Q₂.card = q := hT₂.1 Q₂ (by simp)
      constructor
      · intro hv
        have hoth : (Q₁.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, hQ1c]; omega)
        obtain ⟨w, hw⟩ := hoth
        rcases Finset.mem_erase.mp hw with ⟨hwv, hwQ₁⟩
        have he : ({v, w} : Finset V) ∈ cliqueEdges Q₂ := by
          rw [hE2, ← hE1]; exact pair_mem_cliqueEdges_iff.mpr ⟨hv, hwQ₁, Ne.symm hwv⟩
        exact (pair_mem_cliqueEdges_iff.mp he).1
      · intro hv
        have hoth : (Q₂.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, hQ2c]; omega)
        obtain ⟨w, hw⟩ := hoth
        rcases Finset.mem_erase.mp hw with ⟨hwv, hwQ₂⟩
        have he : ({v, w} : Finset V) ∈ cliqueEdges Q₁ := by
          rw [hE1, ← hE2]; exact pair_mem_cliqueEdges_iff.mpr ⟨hv, hwQ₂, Ne.symm hwv⟩
        exact (pair_mem_cliqueEdges_iff.mp he).1
    subst hQ12
    exact Finset.disjoint_left.mp hdisjT (Finset.mem_singleton_self Q₁) (Finset.mem_singleton_self Q₁)
  -- `usedVerts F = (vertsOf E).image emb`
  have hv_eq : usedVerts F = (vertsOf E).image emb := by
    ext u
    rw [mem_usedVerts_iff, Finset.mem_image]
    constructor
    · rintro ⟨sb, hsb, husb⟩
      simp only [F, simpleTradeToFamily, Multiset.mem_add, Multiset.mem_map, Finset.mem_val] at hsb
      rcases hsb with ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩
      · rcases Multiset.mem_map.mp husb with ⟨x, hxQ, rfl⟩
        exact ⟨x, mem_vertsOf_of_mem_clique hT₁ hq hQ hxQ, rfl⟩
      · rcases Multiset.mem_map.mp husb with ⟨x, hxQ, rfl⟩
        exact ⟨x, mem_vertsOf_of_mem_clique hT₂ hq hQ hxQ, rfl⟩
    · rintro ⟨x, hxE, rfl⟩
      rcases mem_vertsOf_iff.mp hxE with ⟨e, heE, hxe⟩
      obtain ⟨Q, ⟨hQT₁, heQ⟩, _⟩ := unique_clique_of_mem_edges hT₁ heE
      have hxQ : x ∈ Q := (mem_cliqueEdges_iff.mp heQ).1 hxe
      refine ⟨(true, finsetToBlock emb Q), ?_, Multiset.mem_map_of_mem emb hxQ⟩
      simp only [F, simpleTradeToFamily, Multiset.mem_add, Multiset.mem_map, Finset.mem_val]
      exact Or.inl ⟨Q, hQT₁, rfl⟩
  exact ⟨hUnif, hMin, hFcard, hgt2, by rw [hv_eq, Finset.card_image_of_injective _ hinj]⟩

end DKPAbsorberBarrier.MultisetTrade

end
