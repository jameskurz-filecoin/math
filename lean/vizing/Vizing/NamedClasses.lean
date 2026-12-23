module

public import Vizing.Round11
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
# Exact Vizing inequalities from incidence counts and disjoint pairs

In a plane, each point after the first contributes at most q new lines.
The dual estimate holds in projective planes. In affine planes each line
already has just q points. These estimates suffice even for unbalanced sets
of centers, since we only need the total number of uncovered vertices.
-/

namespace Vizing
open Finset Round11

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma gamma_eq_of_four {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (h : FourBound H (4*d)) (hu : gamma H ≤ d) : gamma H = d := by
  obtain ⟨C, hc, he⟩ := exists_min_cover H univ
  have hC := h C
  rw [sdiff_eq_empty_iff_subset.mpr hc, card_empty, he] at hC
  unfold gamma at *
  omega

section Planes
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] {q : ℕ}

/-- A pencil is represented by the finset of all lines through a point. -/
def pointsOn (pencil : P → Finset L) (l : L) : Finset P :=
  univ.filter fun x => l ∈ pencil x

omit [Fintype L] [DecidableEq P] in
@[simp] lemma mem_pointsOn {pencil : P → Finset L} {l : L} {x : P} :
    x ∈ pointsOn pencil l ↔ l ∈ pencil x := by simp [pointsOn]

/-- Projective plane of order q, with no coordinatization assumed. -/
structure ProjectivePlane (P L : Type*) [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] (q : ℕ) where
  pencil : P → Finset L
  card_points : Fintype.card P = q^2 + q + 1
  card_lines : Fintype.card L = q^2 + q + 1
  through_point : ∀ x, (pencil x).card = q + 1
  on_line : ∀ l, (pointsOn pencil l).card = q + 1
  join : ∀ x y, x ≠ y → ∃! l, l ∈ pencil x ∧ l ∈ pencil y
  meet : ∀ l m, l ≠ m → ∃! x, l ∈ pencil x ∧ m ∈ pencil x

/-- Affine plane of order q, with the parallel axiom for points off a line. -/
structure AffinePlane (P L : Type*) [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] (q : ℕ) where
  pencil : P → Finset L
  card_points : Fintype.card P = q^2
  card_lines : Fintype.card L = q^2 + q
  through_point : ∀ x, (pencil x).card = q + 1
  on_line : ∀ l, (pointsOn pencil l).card = q
  join : ∀ x y, x ≠ y → ∃! l, l ∈ pencil x ∧ l ∈ pencil y
  parallel : ∀ l x, l ∉ pencil x →
    ∃! m, m ∈ pencil x ∧ Disjoint (pointsOn pencil m) (pointsOn pencil l)

/-- The bipartite incidence graph of a family of pencils. -/
def leviGraph (pencil : P → Finset L) : SimpleGraph (P ⊕ L) where
  Adj
    | .inl x, .inr l | .inr l, .inl x => l ∈ pencil x
    | _, _ => False
  symm := ⟨by rintro (x|l) (y|m) <;> exact id⟩
  loopless := ⟨by rintro (x|l) <;> exact id⟩

instance (pencil : P → Finset L) : DecidableRel (leviGraph pencil).Adj := by
  rintro (x|l) (y|m) <;> simp only [leviGraph] <;> infer_instance

abbrev ProjectivePlane.leviGraph (π : ProjectivePlane P L q) := Vizing.leviGraph π.pencil
abbrev AffinePlane.leviGraph (π : AffinePlane P L q) := Vizing.leviGraph π.pencil

private lemma union_overlap {A B : Type*} [DecidableEq B] (f : A → Finset B)
    (size : ∀ x, (f x).card = q + 1)
    (meet : ∀ x y, x ≠ y → ∃ b, b ∈ f x ∧ b ∈ f y) (S : Finset A) :
    (S.biUnion f).card ≤ q*S.card + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [biUnion_insert, card_insert_of_notMem hx, Nat.mul_succ]
    rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp [size]
    obtain ⟨b, hb, hb'⟩ := meet x y (by rintro rfl; contradiction)
    have hpos : 0 < (f x ∩ S.biUnion f).card :=
      card_pos.mpr ⟨b, mem_inter.mpr ⟨hb, mem_biUnion.mpr ⟨y, hy, hb'⟩⟩⟩
    have he := card_union_add_card_inter (f x) (S.biUnion f)
    rw [size] at he
    omega

private lemma levi_cover (f : P → Finset L) (C : Finset (P ⊕ L)) :
    (closedNbhdSet (leviGraph f) C).card ≤
      C.card + (C.toLeft.biUnion f).card + (C.toRight.biUnion (pointsOn f)).card := by
  let S := C.toRight.biUnion (pointsOn f)
  let T := C.toLeft.biUnion f
  have sub : closedNbhdSet (leviGraph f) C ⊆ C ∪ S.disjSum T := by
    intro v hv
    obtain ⟨u, hu, h⟩ := mem_closedNbhdSet.mp hv
    rcases mem_closedNbhd.mp h with rfl | h
    · exact mem_union_left _ hu
    apply mem_union_right
    cases u with
    | inl x =>
      cases v with
      | inl => exact False.elim h
      | inr => exact inr_mem_disjSum.mpr (mem_biUnion.mpr ⟨x, mem_toLeft.mpr hu, h⟩)
    | inr l =>
      cases v with
      | inr => exact False.elim h
      | inl => exact inl_mem_disjSum.mpr (mem_biUnion.mpr ⟨l, mem_toRight.mpr hu, mem_pointsOn.mpr h⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_disjSum] at bound
  unfold S T at bound
  omega

-- For c < d, the coverage estimate leaves at least (q+1)(d-c) holes.
private lemma plane_four (f : P → Finset L) {d e : ℕ} (hq : 3 ≤ q)
    (total : Fintype.card P + Fintype.card L = (q+1)*d + e)
    (lines : ∀ x, (f x).card = q + 1)
    (join : ∀ x y, x ≠ y → ∃! l, l ∈ f x ∧ l ∈ f y)
    (pts : ∀ B : Finset L, (B.biUnion (pointsOn f)).card + 1 ≤ q*B.card + e) :
    FourBound (leviGraph f) (4*d) := by
  intro C
  by_cases hd : d ≤ C.card
  · omega
  have h₁ := union_overlap f lines (fun x y h => (join x y h).exists) C.toLeft
  have h₂ := pts C.toRight
  have h₃ := levi_cover f C
  have h₄ := card_sdiff_add_card_eq_card (subset_univ (closedNbhdSet (leviGraph f) C))
  rw [card_univ, Fintype.card_sum, total] at h₄
  have hs := congrArg (q * ·) (card_toLeft_add_card_toRight (u := C))
  rw [Nat.mul_add] at hs
  have slope : q*C.card + 3*d ≤ q*d + 3*C.card := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
    rw [hk]
    linarith only [Nat.mul_le_mul_left k (show C.card ≤ d by omega)]
  linarith only [h₁, h₂, h₃, h₄, hs, slope]

theorem ProjectivePlane.fourBound (π : ProjectivePlane P L q) (hq : 3 ≤ q) :
    FourBound π.leviGraph (4*(2*q)) := by
  apply plane_four π.pencil (e := 2) hq (by rw [π.card_points, π.card_lines]; ring)
    π.through_point π.join
  intro B
  have h := union_overlap (pointsOn π.pencil) π.on_line (fun l m h => by
    simpa only [mem_pointsOn] using (π.meet l m h).exists) B
  omega

theorem AffinePlane.fourBound (π : AffinePlane P L q) (hq : 3 ≤ q) :
    FourBound π.leviGraph (4*(2*q-1)) := by
  apply plane_four π.pencil (e := 1) hq (by
    rw [π.card_points, π.card_lines]
    have h : 2*q-1+1 = 2*q := by omega
    nlinarith [congrArg ((q+1) * ·) h]) π.through_point π.join
  intro B
  have h := card_biUnion_le (s := B) (t := pointsOn π.pencil)
  simp only [π.on_line, sum_const, smul_eq_mul, mul_comm B.card] at h
  omega

private lemma levi_upper (f : P → Finset L) (A : Finset P) (B : Finset L)
    (hp : ∀ x, x ∉ A → ∃ m ∈ B, m ∈ f x)
    (hl : ∀ m, m ∉ B → ∃ x ∈ A, m ∈ f x) :
    gamma (leviGraph f) ≤ A.card + B.card := by
  rw [← card_disjSum]
  apply gammaSet_le_card
  rintro (x|m) _
  · by_cases hx : x ∈ A
    · exact subset_closedNbhdSet _ _ (inl_mem_disjSum.mpr hx)
    obtain ⟨l, hl, h⟩ := hp x hx
    exact mem_closedNbhdSet.mpr ⟨.inr l, inr_mem_disjSum.mpr hl, mem_closedNbhd.mpr (.inr h)⟩
  · by_cases hm : m ∈ B
    · exact subset_closedNbhdSet _ _ (inr_mem_disjSum.mpr hm)
    obtain ⟨p, hp, h⟩ := hl m hm
    exact mem_closedNbhdSet.mpr ⟨.inl p, inl_mem_disjSum.mpr hp, mem_closedNbhd.mpr (.inr h)⟩

/-- Delete the two ends of an incident flag from the line and pencil. -/
theorem ProjectivePlane.gamma_leviGraph (π : ProjectivePlane P L q) (hq : 3 ≤ q) :
    gamma π.leviGraph = 2*q := by
  apply gamma_eq_of_four (π.fourBound hq)
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by rw [π.card_points]; omega)
  obtain ⟨l, hpl⟩ := card_pos.mp (show 0 < (π.pencil p).card by rw [π.through_point]; omega)
  let A := (pointsOn π.pencil l).erase p
  let B := (π.pencil p).erase l
  have ha : A.card = q := by
    unfold A
    rw [card_erase_of_mem (mem_pointsOn.mpr hpl), π.on_line, Nat.add_sub_cancel]
  have hb : B.card = q := by
    unfold B
    rw [card_erase_of_mem hpl, π.through_point, Nat.add_sub_cancel]
  refine (levi_upper π.pencil A B ?_ ?_).trans (by omega)
  · intro x hx
    by_cases h : x = p
    · subst x
      obtain ⟨m, hm⟩ := card_pos.mp (show 0 < B.card by omega)
      exact ⟨m, hm, (mem_erase.mp hm).2⟩
    obtain ⟨m, hm, hm'⟩ := (π.join x p h).exists
    exact ⟨m, mem_erase.mpr ⟨by rintro rfl; exact hx (mem_erase.mpr
      ⟨h, mem_pointsOn.mpr hm⟩), hm'⟩, hm⟩
  · intro m hm
    by_cases h : m = l
    · subst m
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
      exact ⟨x, hx, mem_pointsOn.mp (mem_erase.mp hx).2⟩
    obtain ⟨x, hx, hx'⟩ := (π.meet m l h).exists
    exact ⟨x, mem_erase.mpr ⟨by rintro rfl; exact hm (mem_erase.mpr ⟨h, hx⟩),
      mem_pointsOn.mpr hx'⟩, hx⟩

/-- Take a whole line and all its strict parallels. Uniqueness of the
parallel through each outside point makes these lines pairwise disjoint. -/
theorem AffinePlane.gamma_leviGraph (π : AffinePlane P L q) (hq : 3 ≤ q) :
    gamma π.leviGraph = 2*q-1 := by
  apply gamma_eq_of_four (π.fourBound hq)
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card L by rw [π.card_lines]; omega)
  let A := pointsOn π.pencil l
  let B := univ.filter fun m => Disjoint (pointsOn π.pencil m) A
  have hb (m) : m ∈ B ↔ Disjoint (pointsOn π.pencil m) A := by simp [B]
  have off {m x} (hm : m ∈ B) (hx : x ∈ pointsOn π.pencil m) : l ∉ π.pencil x :=
    fun h => disjoint_left.mp ((hb m).mp hm) hx (mem_pointsOn.mpr h)
  have hd : (B : Set L).PairwiseDisjoint (pointsOn π.pencil) := by
    intro m hm n hn hne
    apply disjoint_left.mpr
    intro x hx hy
    exact hne ((π.parallel l x (off hm hx)).unique
      ⟨mem_pointsOn.mp hx, (hb m).mp hm⟩ ⟨mem_pointsOn.mp hy, (hb n).mp hn⟩)
  have hsize : B.card*q + q ≤ q^2 := by
    have sep : Disjoint (B.biUnion (pointsOn π.pencil)) A := by
      rw [disjoint_left]
      intro x hx h
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      exact off hm hxm (mem_pointsOn.mp h)
    have h := card_le_univ (B.biUnion (pointsOn π.pencil) ∪ A)
    rw [card_union_of_disjoint sep, card_biUnion hd, π.card_points] at h
    simpa only [A, π.on_line, sum_const, smul_eq_mul] using h
  have count : B.card + 1 ≤ q := by
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    simpa [add_mul, sq] using hsize
  have ha : A.card = q := π.on_line l
  refine (levi_upper π.pencil A B ?_ ?_).trans (by omega)
  · intro x hx
    obtain ⟨m, h, hd⟩ := (π.parallel l x (fun h => hx (mem_pointsOn.mpr h))).exists
    exact ⟨m, (hb m).mpr hd, h⟩
  · intro m hm
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (mt (hb m).mpr hm)
    exact ⟨x, hx', mem_pointsOn.mp hx⟩

theorem vizing_projectivePlane (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : ProjectivePlane P L q) (hq : 3 ≤ q)
    [DecidableRel (SimpleGraph.boxProd G π.leviGraph).Adj] :
    gamma G * gamma π.leviGraph ≤ gamma (SimpleGraph.boxProd G π.leviGraph) := by
  refine vizing_four_exact G _ (.inr ?_)
  rw [π.gamma_leviGraph hq]
  exact π.fourBound hq

theorem vizing_affinePlane (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : AffinePlane P L q) (hq : 3 ≤ q)
    [DecidableRel (SimpleGraph.boxProd G π.leviGraph).Adj] :
    gamma G * gamma π.leviGraph ≤ gamma (SimpleGraph.boxProd G π.leviGraph) := by
  refine vizing_four_exact G _ (.inr ?_)
  rw [π.gamma_leviGraph hq]
  exact π.fourBound hq

end Planes

section Kneser
variable {n : ℕ}

/-- Vertices of KG(n,2) are unordered pairs. -/
abbrev PairVertex (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

/-- The Kneser graph on pairs, with disjointness as adjacency. -/
def kneser2Graph (n : ℕ) : SimpleGraph (PairVertex n) where
  Adj a b := Disjoint a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro a h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < a.val.card by rw [a.property]; decide)
    exact disjoint_left.mp h hx hx⟩

instance (n : ℕ) : DecidableRel (kneser2Graph n).Adj :=
  fun a b => inferInstanceAs (Decidable (Disjoint a.val b.val))

-- Count ordinary finsets to avoid carrying subtype proofs in the injections.
private def holes (C : Finset (PairVertex n)) :=
  (univ \ closedNbhdSet (kneser2Graph n) C).image Subtype.val

private lemma hole_of_meets {C : Finset (PairVertex n)} {s : Finset (Fin n)}
    (hs : s.card = 2) (h : ∀ a ∈ C, s ≠ a.val ∧ ¬Disjoint a.val s) :
    s ∈ holes C := by
  refine mem_image.mpr ⟨⟨s, hs⟩, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  intro hc
  obtain ⟨a, ha, hv⟩ := mem_closedNbhdSet.mp hc
  rcases mem_closedNbhd.mp hv with he | hd
  · exact (h a ha).1 (congrArg Subtype.val he)
  · exact (h a ha).2 hd

-- Cross pairs across disjoint parts are all different.
private lemma cross_pairs {A B : Finset (Fin n)} (hd : Disjoint A B)
    {T : Finset (Finset (Fin n))} (h : ∀ x ∈ A, ∀ y ∈ B, ({x,y} : Finset _) ∈ T) :
    A.card * B.card ≤ T.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => {p.1, p.2})
  · intro p hp
    exact h _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
  rintro ⟨x, y⟩ hp ⟨u, v⟩ hr he
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  obtain ⟨hu, hv⟩ := mem_product.mp hr
  change ({x,y} : Finset (Fin n)) = {u,v} at he
  have hxv : x ≠ v := fun e => disjoint_left.mp hd hx (e.symm ▸ hv)
  have huy : u ≠ y := fun e => disjoint_left.mp hd hu (e.symm ▸ hy)
  have h₁ : x ∈ ({u,v} : Finset _) := he ▸ mem_insert_self _ _
  have h₂ : y ∈ ({u,v} : Finset _) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h₁ h₂
  exact Prod.ext (h₁.resolve_right hxv) (h₂.resolve_left (Ne.symm huy))

private lemma one_center (hn : 6 ≤ n) (a : PairVertex n) : 8 ≤ (holes {a}).card := by
  have hsize := card_sdiff_add_card_eq_card (subset_univ a.val)
  rw [card_univ, Fintype.card_fin, a.property] at hsize
  have hd : Disjoint a.val (univ \ a.val) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  refine le_trans ?_ (cross_pairs hd (T := holes {a}) ?_)
  · rw [a.property]; omega
  intro x hx y hy
  have hy' := (mem_sdiff.mp hy).2
  apply hole_of_meets (card_pair (show x ≠ y from fun e => hy' (e ▸ hx)))
  simp only [mem_singleton, forall_eq]
  exact ⟨fun e => hy' (e ▸ mem_insert_of_mem (mem_singleton_self y)),
    not_disjoint_iff.mpr ⟨x, hx, mem_insert_self _ _⟩⟩

private lemma two_disjoint (a b : PairVertex n) (hd : Disjoint a.val b.val) :
    4 ≤ (holes {a,b}).card := by
  refine le_trans ?_ (cross_pairs hd (T := holes {a,b}) ?_)
  · rw [a.property, b.property]
  intro x hx y hy
  have hxb := disjoint_left.mp hd hx
  have hya := disjoint_left.mp hd.symm hy
  apply hole_of_meets (card_pair (show x ≠ y from fun e => hxb (e.symm ▸ hy)))
  simp only [forall_mem_insert, mem_singleton, forall_eq]
  exact ⟨⟨fun e => hya (e ▸ mem_insert_of_mem (mem_singleton_self y)),
    not_disjoint_iff.mpr ⟨x, hx, mem_insert_self _ _⟩⟩,
    ⟨fun e => hxb (e ▸ mem_insert_self x _),
    not_disjoint_iff.mpr ⟨y, hy, mem_insert_of_mem (mem_singleton_self y)⟩⟩⟩

private lemma pair_at (a : PairVertex n) {x : Fin n} (hx : x ∈ a.val) :
    ∃ y, x ≠ y ∧ a.val = {x,y} := by
  obtain ⟨u,v,h,e⟩ := card_eq_two.mp a.property
  rw [e, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨v,h,e⟩
  · exact ⟨u,h.symm,e.trans (pair_comm _ _)⟩

-- For {x,y}, {x,z}, take {y,z} and every {x,w} outside the two centers.
private lemma two_intersect (hn : 6 ≤ n) (a b : PairVertex n) (hab : a ≠ b)
    (hd : ¬Disjoint a.val b.val) : 4 ≤ (holes {a,b}).card := by
  obtain ⟨x, ha, hb⟩ := not_disjoint_iff.mp hd
  obtain ⟨y, hxy, ea⟩ := pair_at a ha
  obtain ⟨z, hxz, eb⟩ := pair_at b hb
  have hyz : y ≠ z := by rintro rfl; exact hab (Subtype.ext (ea.trans eb.symm))
  have h₀ : ({y,z} : Finset _) ∈ holes {a,b} := by
    apply hole_of_meets (card_pair hyz)
    have h : x ∉ ({y,z} : Finset _) := by simp [hxy,hxz]
    simp only [forall_mem_insert, mem_singleton, forall_eq, ea, eb]
    exact ⟨⟨fun e => h (e.symm ▸ mem_insert_self _ _),
      not_disjoint_iff.mpr ⟨y, by simp, by simp⟩⟩,
      ⟨fun e => h (e.symm ▸ mem_insert_self _ _),
      not_disjoint_iff.mpr ⟨z, by simp, by simp⟩⟩⟩
  let B := univ \ ({x,y,z} : Finset (Fin n))
  have sep : Disjoint {x} B := by simp [B]
  have hstar : ({x} : Finset _).card * B.card ≤ ((holes {a,b}).erase {y,z}).card := by
    apply cross_pairs sep
    intro u hu w hw
    obtain rfl := mem_singleton.mp hu
    have hw' := (mem_sdiff.mp hw).2
    simp only [mem_insert, mem_singleton, not_or] at hw'
    have ne : ∀ t, w ≠ t → ({u,w} : Finset _) ≠ {u,t} := by
      intro t ht he
      have : w ∈ ({u,t} : Finset _) := he ▸ mem_insert_of_mem (mem_singleton_self w)
      simp [hw'.1, ht] at this
    refine mem_erase.mpr ⟨?_, hole_of_meets (card_pair (Ne.symm hw'.1)) ?_⟩
    · intro e
      have : u ∈ ({y,z} : Finset _) := e ▸ mem_insert_self _ _
      simp [hxy, hxz] at this
    · simp only [forall_mem_insert, mem_singleton, forall_eq, ea, eb]
      exact ⟨⟨ne y hw'.2.1, not_disjoint_iff.mpr ⟨u, by simp, by simp⟩⟩,
        ⟨ne z hw'.2.2, not_disjoint_iff.mpr ⟨u, by simp, by simp⟩⟩⟩
  have hs := card_sdiff_add_card_eq_card (subset_univ ({x,y,z} : Finset _))
  rw [card_univ, Fintype.card_fin, card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩] at hs
  rw [card_singleton, one_mul, card_erase_of_mem h₀] at hstar
  unfold B at hstar
  omega

theorem kneser2_fourBound (hn : 6 ≤ n) : FourBound (kneser2Graph n) 12 := by
  intro C
  have le : (holes C).card ≤ (univ \ closedNbhdSet (kneser2Graph n) C).card :=
    card_image_le
  by_cases h : 3 ≤ C.card
  · omega
  have hlt : C.card ≤ 2 := by omega
  interval_cases hc : C.card
  · obtain rfl := card_eq_zero.mp hc
    have lower := Nat.choose_le_choose 2 hn
    rw [show Nat.choose 6 2 = 15 by decide] at lower
    simpa [closedNbhdSet, PairVertex, Fintype.card_finset_len] using
      (show 12 ≤ n.choose 2 by omega)
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hc
    have := one_center hn a
    omega
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    have h₄ : 4 ≤ (holes {a,b}).card :=
      (em (Disjoint a.val b.val)).elim (two_disjoint a b) (two_intersect hn a b hab)
    omega

private lemma matching_dominates (a b c : PairVertex n)
    (hab : Disjoint a.val b.val) (hac : Disjoint a.val c.val)
    (hbc : Disjoint b.val c.val) : gamma (kneser2Graph n) ≤ 3 := by
  have dom : IsDomSet (kneser2Graph n) {a,b,c} := by
    intro v _
    by_contra hv
    have meets (p : PairVertex n) (hp : p ∈ ({a,b,c} : Finset _)) :
        ∃ i ∈ p.val, i ∈ v.val :=
      not_disjoint_iff.mp fun hd => hv (mem_closedNbhdSet.mpr
        ⟨p, hp, mem_closedNbhd.mpr (Or.inr hd)⟩)
    obtain ⟨x, hx, hx'⟩ := meets a (by simp)
    obtain ⟨y, hy, hy'⟩ := meets b (by simp)
    obtain ⟨z, hz, hz'⟩ := meets c (by simp)
    have hthree : ({x,y,z} : Finset _).card = 3 :=
      card_eq_three.mpr ⟨x, y, z, fun e => disjoint_left.mp hab hx (e.symm ▸ hy),
        fun e => disjoint_left.mp hac hx (e.symm ▸ hz),
        fun e => disjoint_left.mp hbc hy (e.symm ▸ hz), rfl⟩
    have sub : ({x,y,z} : Finset _) ⊆ v.val := by
      simp only [subset_iff, forall_mem_insert, mem_singleton, forall_eq, hx', hy', hz', and_self]
    have := card_le_card sub
    rw [hthree, v.property] at this
    omega
  refine (gammaSet_le_card dom).trans ?_
  have h₁ := card_insert_le a ({b,c} : Finset _)
  have h₂ := card_insert_le b ({c} : Finset _)
  rw [card_singleton] at h₂
  omega

theorem gamma_kneser2Graph (hn : 6 ≤ n) : gamma (kneser2Graph n) = 3 := by
  apply gamma_eq_of_four (d := 3) (kneser2_fourBound hn)
  let a : PairVertex n := ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, card_pair (by simp [Fin.ext_iff])⟩
  let b : PairVertex n := ⟨{⟨2, by omega⟩, ⟨3, by omega⟩}, card_pair (by simp [Fin.ext_iff])⟩
  let c : PairVertex n := ⟨{⟨4, by omega⟩, ⟨5, by omega⟩}, card_pair (by simp [Fin.ext_iff])⟩
  apply matching_dominates a b c <;> simp [a, b, c, Fin.ext_iff]

theorem vizing_kneser2 (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 6 ≤ n)
    [DecidableRel (SimpleGraph.boxProd G (kneser2Graph n)).Adj] :
    gamma G * gamma (kneser2Graph n) ≤ gamma (SimpleGraph.boxProd G (kneser2Graph n)) := by
  refine vizing_four_exact G _ (.inr ?_)
  rw [gamma_kneser2Graph hn]
  exact kneser2_fourBound hn

end Kneser
end Vizing
