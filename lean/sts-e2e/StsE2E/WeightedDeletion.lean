module

public import StsE2E.SignedLinks

/-! # Section 5. Weighted deletion of an ordered block at a fixed root -/

@[expose] public section
namespace StsE2E
open Finset
open scoped Classical
noncomputable section

def insertLeaveBlock {N i : ℕ} (P : PackingLevel N i) (B : Finset (Fin N))
    (h : B ∈ leaveTriangles P) : PackingLevel N (i+1) :=
  ⟨insert B P.val,(insert_leaveTriangle_packing P h).2⟩

theorem weighted_block_insertion {N i : ℕ} (B : Finset (Fin N))
    (F : PackingLevel N (i+1) → ℝ) :
    (∑ P : PackingLevel N i,
      if h : B ∈ leaveTriangles P then F (insertLeaveBlock P B h) else 0) =
      ∑ Q : PackingLevel N (i+1), if B ∈ Q.val then F Q else 0 := by
  let A := univ.filter fun P : PackingLevel N i => B ∈ leaveTriangles P
  let D := univ.filter fun Q : PackingLevel N (i+1) => B ∈ Q.val
  rw [← sum_filter]
  have ht : ∑ Q ∈ D, F Q =
      ∑ P ∈ A, if h : B ∈ leaveTriangles P then F (insertLeaveBlock P B h) else 0 := by
    symm
    refine sum_bij (fun P hp => insertLeaveBlock P B (mem_filter.mp hp).2) ?_ ?_ ?_ ?_
    · exact fun P _ => mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩
    · intro P hp Q hq heq
      have hP := (insert_leaveTriangle_packing P (mem_filter.mp hp).2).1
      have hQ := (insert_leaveTriangle_packing Q (mem_filter.mp hq).2).1
      have h := congrArg (fun R : PackingLevel N (i+1) => R.val.erase B) heq
      exact Subtype.ext (by simpa [insertLeaveBlock,erase_insert hP,erase_insert hQ] using h)
    · intro Q hQ
      have hB := (mem_filter.mp hQ).2
      obtain ⟨hs,hc,hl⟩ := erase_block_packing Q hB
      let P : PackingLevel N i := ⟨Q.val.erase B,hs,hc⟩
      have hP : B ∈ leaveTriangles P :=
        mem_filter.mpr ⟨mem_univ _,Q.2.1.1 B hB,hl⟩
      exact ⟨P,mem_filter.mpr ⟨mem_univ _,hP⟩,Subtype.ext (insert_erase hB)⟩
    · intro P hp
      simp [(mem_filter.mp hp).2]
  rw [ht]
  symm
  refine sum_subset (filter_subset _ _) fun P hP hn => ?_
  have h : B ∉ leaveTriangles P := fun h => hn (mem_filter.mpr ⟨hP,h⟩)
  simp [h]

theorem linkMatEntry_block {N i : ℕ} (P : PackingLevel N i) (x y z : Fin N) :
    linkMatEntry P x y z = if ({x,y,z} : Finset (Fin N)) ∈ P.val then 1 else 0 := by
  have hiff : (linkMatching N P.val x).Adj y z ↔ ({x,y,z} : Finset (Fin N)) ∈ P.val := by
    refine ⟨fun h => h.2.2.2,fun h => ?_⟩
    have hc := P.2.1.1 _ h
    have h2 (a b : Fin N) : ({a,b} : Finset (Fin N)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    refine ⟨?_,?_,?_,h⟩
    · intro e; subst z; simp at hc; exact (by have := h2 x y; omega)
    · intro e; subst y; simp at hc; exact (by have := h2 x z; omega)
    · intro e; subst z
      rw [show ({x,y,x} : Finset (Fin N)) = {x,y} by ext w; simp; tauto] at hc
      have := h2 x y
      omega
  unfold linkMatEntry
  simp only [hiff]

/-- Insert a triangle, evaluating the test on the packing *after* insertion.
This convention holds any parameters of the test fixed across the shift. -/
def insertedTest {N i : ℕ} (F : PackingLevel N (i+1) → Fin N → ℝ)
    (x : Fin N) (P : PackingLevel N i) (a b : Fin N) : ℝ :=
  if ht : ({x,a,b} : Finset (Fin N)) ∈ leaveTriangles P then
    F (insertLeaveBlock P {x,a,b} ht) a else 0

theorem exact_weighted_deletion {N i : ℕ} [Nonempty (PackingLevel N i)]
    [Nonempty (PackingLevel N (i+1))] (x : Fin N) (F : PackingLevel N (i+1) → Fin N → ℝ) :
    unifExp (fun Q : PackingLevel N (i+1) =>
      ∑ a ∈ univ.erase x, (1 - leaveAdj Q x a) * F Q a) =
    (Fintype.card (PackingLevel N i) : ℝ) / Fintype.card (PackingLevel N (i+1)) *
      unifExp (fun P : PackingLevel N i => ∑ a, ∑ b, insertedTest F x P a b) := by
  have hl (Q : PackingLevel N (i+1)) :
      ∑ a ∈ univ.erase x, (1 - leaveAdj Q x a) * F Q a =
      ∑ a, ∑ b, if ({x,a,b} : Finset (Fin N)) ∈ Q.val then F Q a else 0 := by
    let g := fun a => ∑ b, linkMatEntry Q x a b * F Q a
    have he : ∑ a ∈ univ.erase x, (1 - leaveAdj Q x a) * F Q a = ∑ a, g a := by
      rw [← sum_erase_add _ _ (mem_univ x)]
      have hg : g x = 0 := by simp [g,linkMatEntry,linkMatching]
      rw [hg,add_zero]
      refine sum_congr rfl fun a ha => ?_
      unfold g
      rw [← sum_mul,linkMatEntry_row_sum Q (ne_of_mem_erase ha)]
      unfold leaveAdj
      split <;> simp
    rw [he]
    simp [g,linkMatEntry_block,ite_mul]
  have he : (∑ Q : PackingLevel N (i+1), ∑ a, ∑ b,
        if ({x,a,b} : Finset (Fin N)) ∈ Q.val then F Q a else 0) =
      ∑ P : PackingLevel N i, ∑ a, ∑ b, insertedTest F x P a b := by
    rw [sum_comm, sum_comm (γ := PackingLevel N i)]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_comm (γ := PackingLevel N i)]
    exact sum_congr rfl fun b _ => (weighted_block_insertion {x,a,b} (fun Q => F Q a)).symm
  unfold unifExp
  simp_rw [hl]
  rw [he]
  have hc : (0 : ℝ) < Fintype.card (PackingLevel N i) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

theorem ambient_insert_invariant {N i : ℕ} (hn : 1 ≤ N) (P : PackingLevel N i)
    {B : Finset (Fin N)} (ht : B ∈ leaveTriangles P) {x : Fin N} (hx : x ∈ B) :
    ambientGraphMat hn (insertLeaveBlock P B ht) x = ambientGraphMat hn P x := by
  ext a b
  let u := offRoot hn x a
  let v := offRoot hn x b
  let Q := insertLeaveBlock P B ht
  have hu : u ≠ x := offRoot_ne hn x a
  have hv : v ≠ x := offRoot_ne hn x b
  change leaveAdj Q u v + linkMatEntry Q x u v = leaveAdj P u v + linkMatEntry P x u v
  by_cases huv : u = v
  · simp [huv,leaveAdj_diag,linkMatEntry]
  have hset : ({x,u,v} : Finset (Fin N)) = B ↔ u ∈ B ∧ v ∈ B := by
    constructor
    · intro he; rw [← he]; simp
    · rintro ⟨hu',hv'⟩
      refine eq_of_subset_of_card_le (by
        intro w hw
        simp at hw
        rcases hw with rfl|rfl|rfl <;> assumption) ?_
      rw [(mem_filter.mp ht).2.1]
      simp [hu.symm,hv.symm,huv]
  have he : (leaveGraph N Q.val).Adj u v ↔
      (leaveGraph N P.val).Adj u v ∧ ¬(u ∈ B ∧ v ∈ B) := by
    simp only [leaveGraph,Q,insertLeaveBlock,forall_mem_insert]
    tauto
  rw [linkMatEntry_block,linkMatEntry_block]
  have hm : ({x,u,v} : Finset (Fin N)) ∈ Q.val ↔
      u ∈ B ∧ v ∈ B ∨ ({x,u,v} : Finset (Fin N)) ∈ P.val := by
    rw [← hset]; exact mem_insert
  unfold leaveAdj
  simp only [he,hm]
  by_cases h : u ∈ B ∧ v ∈ B
  · have hadj := (mem_filter.mp ht).2.2 u h.1 v h.2 huv
    have hnot : ({x,u,v} : Finset (Fin N)) ∉ P.val := by
      rw [hset.mpr h]
      exact (insert_leaveTriangle_packing P ht).1
    simp [h,hadj,hnot]
  · simp [h]

theorem insertedTest_eq_zero_off_triangle {N i : ℕ} (F : PackingLevel N (i+1) → Fin N → ℝ)
    (x : Fin N) (P : PackingLevel N i) (a b : Fin N) :
    (leaveAdj P a b + linkMatEntry P x a b) * leaveAdj P x a * leaveAdj P x b *
        insertedTest F x P a b = insertedTest F x P a b := by
  unfold insertedTest
  split_ifs with ht
  · have hq := (mem_filter.mp ht).2
    have hab : a ≠ b := by
      intro e; subst b
      have hc := hq.1
      rw [show ({x,a,a} : Finset (Fin N)) = {x,a} by ext w; simp] at hc
      have h2 : ({x,a} : Finset (Fin N)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      omega
    have hx : x ≠ a := by
      intro e; subst a
      have hc := hq.1
      rw [insert_idem] at hc
      have h2 : ({x,b} : Finset (Fin N)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      omega
    have hy : x ≠ b := by
      intro e; subst b
      have hc := hq.1
      rw [show ({x,a,x} : Finset (Fin N)) = {x,a} by ext w; simp; tauto] at hc
      have h2 : ({x,a} : Finset (Fin N)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      omega
    have h1 := hq.2 x (by simp) a (by simp) hx
    have h2 := hq.2 x (by simp) b (by simp) hy
    have h3 := hq.2 a (by simp) b (by simp) hab
    rw [linkMatEntry_block]
    simp [leaveAdj,h1,h2,h3,(insert_leaveTriangle_packing P ht).1]
  · simp
end
end StsE2E
