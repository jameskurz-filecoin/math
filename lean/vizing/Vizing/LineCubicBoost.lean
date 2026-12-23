module

public import Vizing.CoupledClasses
public import Vizing.LineGraphs

@[expose] public section

/-! # A uniform constant above three quarters for claw-free factors

Round 13 rebuilt an independent set around one row and saved one unit. Here a finite maximization
selects a sparse family of rows, and one independent set absorbs the marks of all of them.
This bounds the rows whose missed labels give no help (`One`), and yields
`γ(G □ H) ≥ (3/4 + 1/25000) γ(G) γ(H)` for every claw-free `H`. -/
namespace Vizing.Boost
open Finset Vizing.Coupled
set_option maxHeartbeats 1000000
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Number of marks with label `v`. -/
def mk (D : Finset (V × W)) (v : W) : ℕ := (univ.filter fun g => v ∈ layerG D g).card
/-- Number of marks in the closed neighborhood of the label `s`. -/
def nb (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (s : W) : ℕ :=
  ∑ g, (closedNbhd H s ∩ layerG D g).card
def psi (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (s : W) : ℕ := nb H D s + mk D s
def load (H : SimpleGraph W) [DecidableRel H.Adj] (J : Finset W) (v : W) : ℕ :=
  (closedNbhd H v ∩ J).card + if v ∈ J then 1 else 0
/-- Row `g` dominates `u` exactly once from outside, and no missed label is adjacent to `u`. -/
def One (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (g : V) (u : W) : Prop :=
  u ∉ layerG D g ∧ closedNbhd H u ⊆ closedNbhdSet H (layerG D g) ∧
    (closedNbhd H u ∩ layerG D g).card = 1
instance (D : Finset (V × W)) (g : V) (u : W) : Decidable (One H D g u) := by unfold One; infer_instance
def ones (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (u : W) : ℕ :=
  (univ.filter fun g => One H D g u).card

omit [Fintype W] in
lemma sum_card_inter (D : Finset (V × W)) (S : Finset W) :
    ∑ g, (S ∩ layerG D g).card = ∑ v ∈ S, mk D v := by
  unfold mk
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← card_filter, filter_mem_eq_inter]

lemma nb_eq (D : Finset (V × W)) (s : W) : nb H D s = ∑ v ∈ closedNbhd H s, mk D v := sum_card_inter D _

lemma sum_mk (D : Finset (V × W)) : ∑ v, mk D v = D.card := by
  rw [← sum_card_inter, ← total D]; simp

/-- Double counting of marks against labels. -/
lemma sum_nb (D : Finset (V × W)) (J : Finset W) :
    ∑ s ∈ J, nb H D s = ∑ v, mk D v * (closedNbhd H v ∩ J).card := by
  have e (s : W) : nb H D s = ∑ v, if s ∈ closedNbhd H v then mk D v else 0 := by
    rw [nb_eq, ← sum_filter]
    exact sum_congr (by ext v; simp [mem_closedNbhd_comm (u := v)]) fun _ _ => rfl
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, inter_comm, mul_comm]

lemma sum_psi (D : Finset (V × W)) (J : Finset W) :
    ∑ s ∈ J, psi H D s = ∑ v, mk D v * load H J v := by
  unfold psi load
  rw [sum_add_distrib, sum_nb]
  simp_rw [mul_add]
  rw [sum_add_distrib]
  congr 1
  simp [mul_ite]

/-- Marks carrying load at most one are saved. -/
lemma saved (hc : ClawFree H) (D : Finset (V × W)) {J U : Finset W} (hj : IsIndep H J)
    (hu : ∀ v ∈ U, load H J v ≤ 1) :
    ∑ s ∈ J, psi H D s + ∑ v ∈ U, mk D v ≤ 2 * D.card := by
  rw [sum_psi, ← sum_mk D, mul_sum, ← univ_inter U, ← filter_mem_eq_inter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have h2 : load H J v ≤ 2 := claw_load hc hj v
  split_ifs with h
  · have := Nat.mul_le_mul_left (mk D v) (hu v h); linarith
  · have := Nat.mul_le_mul_left (mk D v) h2; linarith

lemma union_sum {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → Finset β) (w : β → ℕ) :
    ∑ v ∈ S.biUnion f, w v ≤ ∑ x ∈ S, ∑ v ∈ f x, w v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := f a) (s₂ := S.biUnion f) (f := w)
    omega

lemma meets_iff {T : Finset W} {s : W} : s ∈ closedNbhdSet H T ↔ 1 ≤ (closedNbhd H s ∩ T).card := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos, mem_closedNbhdSet]
  constructor
  · rintro ⟨u,hu,h⟩; exact ⟨u,mem_inter.mpr ⟨mem_closedNbhd_comm.mp h,hu⟩⟩
  · rintro ⟨u,hu⟩
    obtain ⟨h1,h2⟩ := mem_inter.mp hu
    exact ⟨u,h2,mem_closedNbhd_comm.mp h1⟩

/-- Number of rows that dominate `s`. -/
def rows (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (s : W) : ℕ :=
  (univ.filter fun g => s ∈ closedNbhdSet H (layerG D g)).card

lemma nb_split (D : Finset (V × W)) (s : W) :
    nb H D s = rows H D s + ∑ g, ((closedNbhd H s ∩ layerG D g).card - 1) := by
  unfold nb rows
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  split_ifs with h
  · have := meets_iff.mp h; omega
  · have : ¬ 1 ≤ _ := fun k => h (meets_iff.mpr k)
    omega

section Rows
variable {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D)
include hd

lemma rows_rho (s : W) : 2 * gamma G ≤ rows H D s + mk D s + rho G := by
  have a := paired hd {s}
  rw [card_singleton, mul_one, one_mul, sum_add_distrib] at a
  have e (L : V → Finset W) : ∑ g, (L g ∩ {s}).card = (univ.filter fun g => s ∈ L g).card := by
    rw [card_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : s ∈ L g <;> simp [h]
  rw [e, e] at a
  exact a

lemma rows_gamma (s : W) : gamma G ≤ rows H D s := by
  apply gammaSet_le_card
  intro g _
  by_cases h : s ∈ closedNbhdSet H (layerG D g)
  · exact subset_closedNbhdSet G _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨u,e,m⟩ := missed hd h
  exact mem_closedNbhdSet.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,subset_closedNbhdSet H _ m⟩,
    mem_closedNbhd.mpr (.inr e.symm)⟩

/-- Only the rows in `One` can leave the pairing incomplete. -/
lemma psi_ones (s : W) : 2 * gamma G ≤ psi H D s + ones H D s := by
  let A := univ.filter fun g => s ∈ closedNbhdSet H (layerG D g)
  let C := univ.filter fun g => s ∈ layerG D g ∨
    (s ∉ layerG D g ∧ closedNbhd H s ⊆ closedNbhdSet H (layerG D g))
  have h : 2 * gamma G ≤ A.card + C.card := by
    apply Round13.half
    · intro g hg
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp hg).2 with h | h
      · exact subset_closedNbhdSet H _ h
      · exact h.2 (self_mem_closedNbhd H s)
    · intro g hg
      obtain ⟨u,e,m⟩ := missed hd (fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact mem_closedNbhdSet.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,.inl m⟩,mem_closedNbhd.mpr (.inr e.symm)⟩
    · intro g _ hn
      have h1 : s ∉ layerG D g := fun h => hn (mem_filter.mpr ⟨mem_univ _,.inl h⟩)
      have h2 : ¬ closedNbhd H s ⊆ closedNbhdSet H (layerG D g) :=
        fun h => hn (mem_filter.mpr ⟨mem_univ _,.inr ⟨h1,h⟩⟩)
      obtain ⟨y,hy,hz⟩ := not_subset.mp h2
      obtain ⟨u,e,m⟩ := missed hd hz
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,mem_closedNbhdSet.mpr ⟨y,m,mem_closedNbhd_comm.mp hy⟩⟩,e⟩
  refine h.trans ?_
  unfold psi nb mk ones A C
  simp_rw [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases h1 : s ∈ layerG D g
  · have h2 : s ∈ closedNbhdSet H (layerG D g) := subset_closedNbhdSet H _ h1
    have := meets_iff.mp h2
    simp only [h1,h2,ite_true,true_or]; omega
  by_cases h2 : closedNbhd H s ⊆ closedNbhdSet H (layerG D g)
  · have h3 := h2 (self_mem_closedNbhd H s)
    have h4 := meets_iff.mp h3
    by_cases h5 : (closedNbhd H s ∩ layerG D g).card = 1
    · have : One H D g s := ⟨h1,h2,h5⟩
      simp only [h1,h2,h3,this,ite_true,ite_false,not_false_eq_true,true_and,or_true]; omega
    · simp only [h1,h2,h3,ite_true,ite_false,not_false_eq_true,true_and,or_true]; omega
  · by_cases h3 : s ∈ closedNbhdSet H (layerG D g)
    · have h4 := meets_iff.mp h3
      simp only [h1,h2,h3,ite_true,ite_false,and_false,or_false]; omega
    · simp only [h1,h2,h3,ite_false,and_false,or_false]; omega

lemma psi_rho (s : W) : 2 * gamma G ≤ psi H D s + rho G := by
  have := rows_rho hd s; have := nb_split (H := H) D s; unfold psi; omega

lemma psi_gamma (s : W) : gamma G + mk D s ≤ psi H D s := by
  have := rows_gamma hd s; have := nb_split (H := H) D s; unfold psi; omega

/-- The common budget. With `E = 2|D| - (2γ(G) - ρ(G)) γ(H)`, a part `S` of an independent
dominating set pays little more than `2γ(G) - ρ(G)` per label, and few marks are saved. -/
lemma budget (hc : ClawFree H) {J S U : Finset W} (hj : IsIndep H J) (dom : IsDomSet H J) (hs : S ⊆ J)
    (hu : ∀ v ∈ U, load H J v ≤ 1) :
    (∑ s ∈ S, (psi H D s : ℝ)) + ∑ v ∈ U, (mk D v : ℝ) + (2 * gamma G - rho G) * gamma H ≤
      2 * D.card + (2 * gamma G - rho G) * S.card := by
  have a := saved hc D hj hu
  have b : (2 * (gamma G : ℝ) - rho G) * (J \ S).card ≤ ∑ s ∈ J \ S, (psi H D s : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun s _ => ?_
    have : (2 * gamma G : ℝ) ≤ psi H D s + rho G := by exact_mod_cast psi_rho hd s
    linarith
  have c := card_sdiff_add_card_eq_card hs
  have g : gamma H ≤ J.card := gammaSet_le_card dom
  rw [← sum_sdiff hs] at a
  have p : (rho G : ℝ) ≤ gamma G := by exact_mod_cast rho_le G
  have g0 : (0 : ℝ) ≤ gamma G := Nat.cast_nonneg _
  rify at a c g
  have := mul_le_mul_of_nonneg_left g (show 0 ≤ 2 * (gamma G : ℝ) - rho G by linarith)
  rw [← c] at this
  linarith
end Rows

/-- In a claw-free graph a neighbor of a vertex with two independent neighbors is close to one of them. -/
lemma touch (hc : ClawFree H) {I : Finset W} (hi : IsIndep H I) {q x y l : W} (hq : q ∉ I)
    (hx : x ∈ closedNbhd H q ∩ I) (hy : y ∈ closedNbhd H q ∩ I) (hn : x ≠ y) (hl : l ∈ closedNbhd H q) :
    l ∈ closedNbhd H x ∨ l ∈ closedNbhd H y := by
  have ad {u} (h : u ∈ closedNbhd H q ∩ I) : H.Adj q u := by
    obtain ⟨h1,h2⟩ := mem_inter.mp h
    rcases mem_closedNbhd.mp h1 with rfl | e
    · exact (hq h2).elim
    · exact e
  rcases mem_closedNbhd.mp hl with rfl | e
  · exact .inl (mem_closedNbhd.mpr (.inr (ad hx).symm))
  by_cases h1 : l = x
  · exact .inl (mem_closedNbhd.mpr (.inl h1))
  by_cases h2 : l = y
  · exact .inr (mem_closedNbhd.mpr (.inl h2))
  rcases hc q x y l (ad hx) (ad hy) e hn (Ne.symm h1) (Ne.symm h2) with a | a | a
  · exact (hi _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2 a).elim
  · exact .inl (mem_closedNbhd.mpr (.inr a))
  · exact .inr (mem_closedNbhd.mpr (.inr a))

/-! ## Selecting a sparse family of rows -/

/-- How many selected rows contain `x`. -/
def deg (R : V → Finset W) (F : Finset V) (x : W) : ℕ := (F.filter fun g => x ∈ R g).card

omit [Fintype V] [Fintype W] in
lemma deg_insert (R : V → Finset W) {F : Finset V} {g : V} (hg : g ∉ F) (x : W) :
    deg R (insert g F) x = deg R F x + if x ∈ R g then 1 else 0 := by
  unfold deg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem fun k => hg (mem_filter.mp k).1]
  · rfl

omit [Fintype W] in
/-- A family maximizing value minus overlaps. -/
lemma select (I : Finset W) (R : V → Finset W) (hr : ∀ g, R g ⊆ I) (y : V → ℝ) (A : ℝ) :
    ∃ F : Finset V, A * ∑ x ∈ I, ((deg R F x - 1 : ℕ) : ℝ) ≤ ∑ g ∈ F, y g ∧
      ∀ g, g ∉ F → y g ≤ A * ((R g).filter fun x => 1 ≤ deg R F x).card := by
  obtain ⟨F,-,mx⟩ := (univ : Finset (Finset V)).exists_max_image
    (fun F => ∑ g ∈ F, y g - A * ∑ x ∈ I, ((deg R F x - 1 : ℕ) : ℝ)) univ_nonempty
  refine ⟨F,?_,fun g hg => ?_⟩
  · have := mx ∅ (mem_univ _)
    simp [deg] at this
    exact this
  have h := mx (insert g F) (mem_univ _)
  rw [sum_insert hg] at h
  have e : ∑ x ∈ I, ((deg R (insert g F) x - 1 : ℕ) : ℝ) = ∑ x ∈ I, ((deg R F x - 1 : ℕ) : ℝ) +
      ((R g).filter fun x => 1 ≤ deg R F x).card := by
    have : ((R g).filter fun x => 1 ≤ deg R F x).card = ∑ x ∈ I, if x ∈ R g ∧ 1 ≤ deg R F x then 1 else 0 := by
      rw [← card_filter]
      congr 1; ext x; simp only [mem_filter]
      exact ⟨fun h => ⟨hr g h.1,h⟩,fun h => h.2⟩
    rw [this]; push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [deg_insert R hg]
    by_cases h1 : x ∈ R g <;> by_cases h2 : 1 ≤ deg R F x
    · simp only [h1,h2,and_self,ite_true]
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h2
      rw [hk]; push_cast [Nat.add_sub_cancel_left, show 1 + k + 1 - 1 = k + 1 by omega]; ring
    · have : deg R F x = 0 := by omega
      simp [h1,this]
    · simp [h1]
    · simp [h1]
  rw [e] at h
  linarith

/-- Marks of low load, for the reference set `I`. -/
def low (H : SimpleGraph W) [DecidableRel H.Adj] (I : Finset W) : Finset W :=
  univ.filter fun v => v ∉ I ∧ (closedNbhd H v ∩ I).card ≤ 1
/-- Waste of the row `g` with respect to `I`. -/
def waste (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (I : Finset W) (g : V) : ℕ :=
  (low H I ∩ layerG D g).card + ∑ x ∈ I, ((closedNbhd H x ∩ layerG D g).card - 1)
/-- Labels with two neighbors in `I`, both of them light. -/
noncomputable def two (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (I : Finset W) (L : ℝ) : Finset W :=
  univ.filter fun u => u ∉ I ∧ (closedNbhd H u ∩ I).card = 2 ∧ ∀ x ∈ closedNbhd H u ∩ I, (psi H D x : ℝ) ≤ L
/-- Weight of the labels in `O` that row `g` dominates once without help. -/
def val (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (O : Finset W) (g : V) : ℕ :=
  ∑ u ∈ O, if One H D g u then mk D u else 0
def reach (H : SimpleGraph W) [DecidableRel H.Adj] (D : Finset (V × W)) (I : Finset W) (g : V) : Finset W :=
  closedNbhdSet H (layerG D g) ∩ I

omit [Fintype V] in
/-- Selected marks lost when passing to an independent subset. -/
lemma lost (hc : ClawFree H) (D : Finset (V × W)) {I : Finset W} (hi : IsIndep H I) (F : Finset V)
    {L : Finset W} (hl : L ⊆ F.biUnion (layerG D)) (hcov : Covers H L (F.biUnion (layerG D))) :
    (F.biUnion (layerG D) \ L).card ≤ ∑ x ∈ I, (deg (reach H D I) F x - 1) + ∑ g ∈ F, waste H D I g := by
  let X := F.biUnion (layerG D)
  let piece : W → Finset W := fun x => if (closedNbhd H x ∩ L).Nonempty then (closedNbhd H x ∩ X) \ L else ∅
  have sub : X \ L ⊆ (F.biUnion fun g => low H I ∩ layerG D g) ∪ I.biUnion piece := by
    intro q hq
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hq
    obtain ⟨l,ll,lq⟩ := mem_closedNbhdSet.mp (hcov hx)
    have into {x} (h1 : x ∈ I) (h2 : q ∈ closedNbhd H x) (h3 : l ∈ closedNbhd H x) :
        q ∈ (F.biUnion fun g => low H I ∩ layerG D g) ∪ I.biUnion piece := by
      refine mem_union_right _ (mem_biUnion.mpr ⟨x,h1,?_⟩)
      have : (closedNbhd H x ∩ L).Nonempty := ⟨l,mem_inter.mpr ⟨h3,ll⟩⟩
      simp only [piece,this,ite_true]
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨h2,hx⟩,hn⟩
    by_cases h1 : q ∈ I
    · exact into h1 (self_mem_closedNbhd H q) (mem_closedNbhd_comm.mp lq)
    by_cases h2 : (closedNbhd H q ∩ I).card ≤ 1
    · obtain ⟨g,hg,hm⟩ := mem_biUnion.mp hx
      exact mem_union_left _ (mem_biUnion.mpr ⟨g,hg,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1,h2⟩,hm⟩⟩)
    obtain ⟨x,y,hx',hy',hne⟩ := one_lt_card_iff.mp (not_le.mp h2)
    rcases touch hc hi h1 hx' hy' hne (mem_closedNbhd_comm.mp lq) with h | h
    · exact into (mem_inter.mp hx').2 (mem_closedNbhd_comm.mp (mem_inter.mp hx').1) h
    · exact into (mem_inter.mp hy').2 (mem_closedNbhd_comm.mp (mem_inter.mp hy').1) h
  have size (x : W) (hx : x ∈ I) : (piece x).card ≤ (deg (reach H D I) F x - 1) +
      ∑ g ∈ F, ((closedNbhd H x ∩ layerG D g).card - 1) := by
    by_cases h : (closedNbhd H x ∩ L).Nonempty
    · simp only [piece,h,ite_true]
      have e1 : ((closedNbhd H x ∩ X) \ L).card + (closedNbhd H x ∩ L).card ≤ (closedNbhd H x ∩ X).card := by
        rw [← card_union_of_disjoint]
        · apply card_le_card
          intro v hv
          rcases mem_union.mp hv with h | h
          · exact (mem_sdiff.mp h).1
          · exact mem_inter.mpr ⟨(mem_inter.mp h).1,hl (mem_inter.mp h).2⟩
        · rw [disjoint_left]
          exact fun v h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
      have e2 : (closedNbhd H x ∩ X).card ≤ ∑ g ∈ F, (closedNbhd H x ∩ layerG D g).card := by
        rw [inter_biUnion]; exact card_biUnion_le
      have e3 : ∑ g ∈ F, (closedNbhd H x ∩ layerG D g).card = deg (reach H D I) F x +
          ∑ g ∈ F, ((closedNbhd H x ∩ layerG D g).card - 1) := by
        unfold deg
        rw [card_filter, ← sum_add_distrib]
        refine sum_congr rfl fun g _ => ?_
        by_cases k : x ∈ closedNbhdSet H (layerG D g)
        · have : x ∈ reach H D I g := mem_inter.mpr ⟨k,hx⟩
          have := meets_iff.mp k
          simp only [*,ite_true]; omega
        · have k' : x ∉ reach H D I g := fun h => k (mem_inter.mp h).1
          have : ¬ 1 ≤ _ := fun h => k (meets_iff.mpr h)
          simp only [k',ite_false]; omega
      have := card_pos.mpr h
      omega
    · simp only [piece,h,ite_false,card_empty]; exact Nat.zero_le _
  calc (X \ L).card ≤ _ := card_le_card sub
    _ ≤ (F.biUnion fun g => low H I ∩ layerG D g).card + (I.biUnion piece).card := card_union_le _ _
    _ ≤ ∑ g ∈ F, (low H I ∩ layerG D g).card + ∑ x ∈ I, (piece x).card :=
        add_le_add card_biUnion_le card_biUnion_le
    _ ≤ ∑ g ∈ F, (low H I ∩ layerG D g).card + ∑ x ∈ I, ((deg (reach H D I) F x - 1) +
          ∑ g ∈ F, ((closedNbhd H x ∩ layerG D g).card - 1)) := Nat.add_le_add_left (sum_le_sum size) _
    _ = _ := by
        unfold waste
        rw [sum_add_distrib, sum_add_distrib, sum_comm (s := I)]; ring

/-- The values of a selected family are paid by saved marks, up to overlaps and waste. -/
lemma family {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) (hc : ClawFree H) {I : Finset W}
    (hi : IsIndep H I) {Λ : ℝ} (hΛ : 0 ≤ Λ) (F : Finset V) :
    ∑ g ∈ F, (val H D (two H D I Λ) g : ℝ) + (2 * gamma G - rho G) * gamma H ≤ 2 * D.card +
      (2 * gamma G - rho G) * (2 * (∑ x ∈ I, ((deg (reach H D I) F x - 1 : ℕ) : ℝ) + ∑ g ∈ F, (waste H D I g : ℝ)))
      + 2 * Λ * ∑ x ∈ I, ((deg (reach H D I) F x - 1 : ℕ) : ℝ) := by
  classical
  let X := F.biUnion (layerG D)
  let k := deg (reach H D I) F
  obtain ⟨L,lx,li,lc⟩ := exists_max_indep_subset H X
  obtain ⟨J,lj,ji,jd⟩ := extend H li
  let B := J.filter fun j => ∃ q ∈ X \ L, j ∈ closedNbhd H q
  let U := univ.filter fun v => load H J v ≤ 1
  let I' := I.filter fun x => 2 ≤ k x ∧ (psi H D x : ℝ) ≤ Λ
  have cb : B.card ≤ 2 * (X \ L).card := by
    have : B ⊆ (X \ L).biUnion fun q => closedNbhd H q ∩ J := by
      intro j hj
      obtain ⟨h1,q,h2,h3⟩ := mem_filter.mp hj
      exact mem_biUnion.mpr ⟨q,h2,mem_inter.mpr ⟨h3,h1⟩⟩
    rw [mul_comm]
    refine (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun q _ => ?_)
    have := claw_load hc ji q; omega
  have key (u : W) (hu : u ∈ two H D I Λ) :
      mk D u * (F.filter fun g => One H D g u).card ≤
        (∑ x ∈ I', if x ∈ closedNbhd H u then k x * mk D u else 0) + (if u ∈ U then mk D u else 0) +
        ∑ j ∈ B, if j ∈ closedNbhd H u then mk D u else 0 := by
    obtain ⟨-,hu1,hu2,hu3⟩ := mem_filter.mp hu
    obtain ⟨s,s',hne,hpair⟩ := card_eq_two.mp hu2
    have hs : s ∈ closedNbhd H u ∩ I := by rw [hpair]; simp
    have hs' : s' ∈ closedNbhd H u ∩ I := by rw [hpair]; simp
    have inr {g x} (h : One H D g u) (hx : x ∈ closedNbhd H u ∩ I) : x ∈ reach H D I g :=
      mem_inter.mpr ⟨h.2.1 (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
    have cnt {x} (hx : x ∈ closedNbhd H u ∩ I) : (F.filter fun g => One H D g u).card ≤ k x :=
      card_le_card fun g hg => mem_filter.mpr ⟨(mem_filter.mp hg).1,inr (mem_filter.mp hg).2 hx⟩
    by_cases big : ∃ x ∈ closedNbhd H u ∩ I, 2 ≤ k x
    · obtain ⟨x,hx,h2⟩ := big
      have : k x * mk D u ≤ ∑ x ∈ I', if x ∈ closedNbhd H u then k x * mk D u else 0 := by
        have hm : x ∈ I' := mem_filter.mpr ⟨(mem_inter.mp hx).2,h2,hu3 x hx⟩
        refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hm)
        rw [ite_eq_left (mem_inter.mp hx).1]
      have := Nat.mul_le_mul_left (mk D u) (cnt hx)
      linarith [Nat.zero_le (if u ∈ U then mk D u else 0),
        Nat.zero_le (∑ j ∈ B, if j ∈ closedNbhd H u then mk D u else 0)]
    push Not at big
    by_cases h0 : (F.filter fun g => One H D g u) = ∅
    · rw [h0]; simp
    obtain ⟨g,hg⟩ := ne_empty_iff_nonempty.mp h0
    obtain ⟨gF,ho⟩ := mem_filter.mp hg
    have c1 : (F.filter fun g => One H D g u).card ≤ 1 := by have := cnt hs; have := big s hs; omega
    obtain ⟨w,hw⟩ := card_eq_one.mp ho.2.2
    have ww : w ∈ layerG D g := (mem_inter.mp (hw ▸ mem_singleton_self w : w ∈ closedNbhd H u ∩ layerG D g)).2
    -- another selected row reaching `N[u]` would overlap
    have solo {g' j} (h1 : g' ∈ F) (h2 : j ∈ layerG D g') (h3 : j ∈ closedNbhd H u) : g' = g := by
      by_contra hn
      have far {x} (hx : x ∈ closedNbhd H u ∩ I) (hj : j ∈ closedNbhd H x) : False := by
        have a : x ∈ reach H D I g' := mem_inter.mpr ⟨mem_closedNbhdSet.mpr ⟨j,h2,mem_closedNbhd_comm.mp hj⟩,(mem_inter.mp hx).2⟩
        have : 2 ≤ k x := by
          have : ({g,g'} : Finset V) ⊆ F.filter fun g => x ∈ reach H D I g := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_filter.mpr ⟨gF,inr ho hx⟩
            · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨h1,a⟩
          have := card_le_card this
          rwa [card_pair (Ne.symm hn)] at this
        have := big x hx; omega
      rcases touch hc hi hu1 hs hs' hne h3 with h | h
      · exact far hs h
      · exact far hs' h
    have goal : u ∈ U ∨ ∃ j ∈ B, j ∈ closedNbhd H u := by
      by_contra hn
      push Not at hn
      apply hn.1
      have sub : closedNbhd H u ∩ J ⊆ {w} := by
        intro j hj
        obtain ⟨j1,j2⟩ := mem_inter.mp hj
        by_cases jx : j ∈ X
        · obtain ⟨g',h1,h2⟩ := mem_biUnion.mp jx
          rw [solo h1 h2 j1] at h2
          rw [← hw]; exact mem_inter.mpr ⟨j1,h2⟩
        · exfalso
          obtain ⟨q,q1,q2⟩ := mem_closedNbhdSet.mp (ho.2.1 j1)
          have qx : q ∈ X := mem_biUnion.mpr ⟨g,gF,q1⟩
          have ql : q ∉ L := by
            intro h
            rcases mem_closedNbhd.mp q2 with rfl | e
            · exact jx qx
            · exact ji q (lj h) j j2 e
          exact hn.2 j (mem_filter.mpr ⟨j2,q,mem_sdiff.mpr ⟨qx,ql⟩,q2⟩) j1
      have nu : u ∉ J := by
        intro h
        have := mem_singleton.mp (sub (mem_inter.mpr ⟨self_mem_closedNbhd H u,h⟩))
        exact ho.1 (this ▸ ww)
      have := card_le_card sub
      rw [card_singleton] at this
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      unfold load
      simp only [nu,ite_false]; omega
    have m1 := Nat.mul_le_mul_left (mk D u) c1
    rcases goal with h | ⟨j,h1,h2⟩
    · simp only [h,ite_true]
      linarith [Nat.zero_le (∑ x ∈ I', if x ∈ closedNbhd H u then k x * mk D u else 0),
        Nat.zero_le (∑ j ∈ B, if j ∈ closedNbhd H u then mk D u else 0)]
    · have : mk D u ≤ ∑ j ∈ B, if j ∈ closedNbhd H u then mk D u else 0 := by
        refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) h1)
        rw [ite_eq_left h2]
      linarith [Nat.zero_le (∑ x ∈ I', if x ∈ closedNbhd H u then k x * mk D u else 0),
        Nat.zero_le (if u ∈ U then mk D u else 0)]
  have nbs (s : W) (c : ℕ) : ∑ u, (if s ∈ closedNbhd H u then c * mk D u else 0) = c * nb H D s := by
    rw [nb_eq, mul_sum, ← sum_filter]
    exact sum_congr (by ext v; simp [mem_closedNbhd_comm (u := v)]) fun _ _ => rfl
  have sum1 : ∑ g ∈ F, val H D (two H D I Λ) g ≤ ∑ x ∈ I', k x * nb H D x + ∑ v ∈ U, mk D v + ∑ j ∈ B, nb H D j := by
    have e : ∑ g ∈ F, val H D (two H D I Λ) g = ∑ u ∈ two H D I Λ, mk D u * (F.filter fun g => One H D g u).card := by
      unfold val
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [e]
    refine (sum_le_sum key).trans ((sum_le_sum_of_subset (subset_univ _)).trans ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_comm (t := B)]
    refine le_of_eq (congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun x _ => nbs x _) (by simp)) (sum_congr rfl fun j _ => ?_))
    simpa using nbs j 1
  have big : (∑ x ∈ I', (k x : ℝ) * nb H D x) ≤ 2 * Λ * ∑ x ∈ I, ((k x - 1 : ℕ) : ℝ) := by
    rw [mul_sum]
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    obtain ⟨-,h2,h3⟩ := mem_filter.mp hx
    have h4 : (nb H D x : ℝ) ≤ Λ := le_trans (by exact_mod_cast Nat.le_add_right _ _) h3
    have h5 : (k x : ℝ) ≤ 2 * ((k x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k x ≤ 2 * (k x - 1))
    calc (k x : ℝ) * nb H D x ≤ k x * Λ := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ ≤ 2 * ((k x - 1 : ℕ) : ℝ) * Λ := mul_le_mul_of_nonneg_right h5 hΛ
      _ = _ := by ring
  have bd := budget hd hc ji jd (S := B) (U := U) (filter_subset _ _) fun v hv => (mem_filter.mp hv).2
  have pb : ∑ j ∈ B, (nb H D j : ℝ) ≤ ∑ j ∈ B, (psi H D j : ℝ) :=
    sum_le_sum fun j _ => by exact_mod_cast Nat.le_add_right _ _
  have ls := lost hc D hi F lx lc
  have p : (rho G : ℝ) ≤ gamma G := by exact_mod_cast rho_le G
  have g0 : (0 : ℝ) ≤ gamma G := Nat.cast_nonneg _
  have cb' : (B.card : ℝ) ≤ 2 * (∑ x ∈ I, ((k x - 1 : ℕ) : ℝ) + ∑ g ∈ F, (waste H D I g : ℝ)) := by
    exact_mod_cast cb.trans (Nat.mul_le_mul_left 2 ls)
  have := mul_le_mul_of_nonneg_left cb' (show 0 ≤ 2 * (gamma G : ℝ) - rho G by linarith)
  have s1 : ∑ g ∈ F, (val H D (two H D I Λ) g : ℝ) ≤ ∑ x ∈ I', (k x : ℝ) * nb H D x + ∑ v ∈ U, (mk D v : ℝ) + ∑ j ∈ B, (nb H D j : ℝ) := by
    exact_mod_cast sum1
  change _ ≤ _ + _ * (2 * (∑ x ∈ I, ((k x - 1 : ℕ) : ℝ) + _)) + 2 * Λ * ∑ x ∈ I, ((k x - 1 : ℕ) : ℝ)
  linarith

/-- The total value over all rows is small. Here `q = 2γ(G) - ρ(G)`. -/
lemma values {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) (hc : ClawFree H) {I : Finset W}
    (hi : IsIndep H I) (dom : IsDomSet H I) {Λ κ q E : ℝ} (hΛ : 0 ≤ Λ) (hκ : 0 < κ)
    (hq : q = 2 * gamma G - rho G) (hE : E = 2 * D.card - q * gamma H) :
    κ * ∑ g, (val H D (two H D I Λ) g : ℝ) ≤ κ * (2 * q * E + 2 * κ * D.card + (2 * q + 2 * Λ) * E)
      + (2 * q + 2 * Λ) * q * E := by
  let R := reach H D I
  let θ := fun g => (val H D (two H D I Λ) g : ℝ)
  have p : (rho G : ℝ) ≤ gamma G := by exact_mod_cast rho_le G
  have g0 : (0 : ℝ) ≤ gamma G := Nat.cast_nonneg _
  have q0 : 0 ≤ q := by rw [hq]; linarith
  let A := 2 * q + 2 * Λ
  have A0 : 0 ≤ A := by positivity
  obtain ⟨F,h1,h2⟩ := select I R (fun g => inter_subset_right)
    (fun g => θ g - 2 * q * waste H D I g - κ * (R g).card) A
  have fam := family hd hc hi hΛ F
  rw [← hq] at fam
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h1
  let P := I.filter fun x => 1 ≤ deg R F x
  have hP : (P.card : ℝ) ≤ ∑ g ∈ F, ((R g).card : ℝ) := by
    have : P ⊆ F.biUnion R := by
      intro x hx
      obtain ⟨g,hg⟩ := card_pos.mp (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨g,(mem_filter.mp hg).1,(mem_filter.mp hg).2⟩
    exact_mod_cast (card_le_card this).trans card_biUnion_le
  have hPE : κ * P.card ≤ E := by
    have := mul_le_mul_of_nonneg_left hP hκ.le
    have e : A * ∑ x ∈ I, ((deg R F x - 1 : ℕ) : ℝ) = q * (2 * ∑ x ∈ I, ((deg R F x - 1 : ℕ) : ℝ))
      + 2 * Λ * ∑ x ∈ I, ((deg R F x - 1 : ℕ) : ℝ) := by ring
    change _ ≤ _ + q * (2 * (∑ x ∈ I, ((deg R F x - 1 : ℕ) : ℝ) + _)) + 2 * Λ * ∑ x ∈ I, ((deg R F x - 1 : ℕ) : ℝ) at fam
    rw [e] at h1
    change _ ≤ ∑ g ∈ F, (val H D (two H D I Λ) g : ℝ) - _ - _ at h1
    linarith
  have fil (g : V) : (R g).filter (fun x => 1 ≤ deg R F x) = R g ∩ P := by
    ext x; simp only [P,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,(mem_inter.mp h.1).2,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have each (g : V) : θ g ≤ 2 * q * waste H D I g + κ * (R g).card + A * (R g ∩ P).card := by
    by_cases hg : g ∈ F
    · have e : R g ∩ P = R g := inter_eq_left.mpr fun x hx =>
        mem_filter.mpr ⟨(mem_inter.mp hx).2,card_pos.mpr ⟨g,mem_filter.mpr ⟨hg,hx⟩⟩⟩
      rw [e]
      have : θ g ≤ Λ * (R g).card := by
        let S := (R g).filter fun x => (psi H D x : ℝ) ≤ Λ
        have a : val H D (two H D I Λ) g ≤ ∑ x ∈ S, nb H D x := by
          have b : (two H D I Λ).filter (One H D g) ⊆ S.biUnion (closedNbhd H) := by
            intro u hu
            obtain ⟨u1,u2⟩ := mem_filter.mp hu
            obtain ⟨-,-,h2,h3⟩ := mem_filter.mp u1
            obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (closedNbhd H u ∩ I).card by omega)
            exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_inter.mpr ⟨u2.2.1 (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩,h3 x hx⟩,
              mem_closedNbhd_comm.mp (mem_inter.mp hx).1⟩
          unfold val
          rw [← sum_filter]
          refine (sum_le_sum_of_subset b).trans ((union_sum _ _ _).trans_eq ?_)
          first | done | exact sum_congr rfl fun x _ => (nb_eq D x).symm
        have b : (∑ x ∈ S, (nb H D x : ℝ)) ≤ ∑ x ∈ S, Λ := sum_le_sum fun x hx =>
          le_trans (by exact_mod_cast Nat.le_add_right _ _) (mem_filter.mp hx).2
        rw [sum_const, nsmul_eq_mul] at b
        have c : (S.card : ℝ) ≤ (R g).card := by exact_mod_cast card_le_card (filter_subset _ _)
        have a' : (val H D (two H D I Λ) g : ℝ) ≤ ∑ x ∈ S, (nb H D x : ℝ) := by exact_mod_cast a
        change (val H D (two H D I Λ) g : ℝ) ≤ _
        nlinarith [mul_le_mul_of_nonneg_right c hΛ]
      have w0 : (0:ℝ) ≤ 2 * q * waste H D I g := by positivity
      have r0 : (0:ℝ) ≤ (R g).card := Nat.cast_nonneg _
      have : Λ * (R g).card ≤ A * (R g).card := mul_le_mul_of_nonneg_right (by show Λ ≤ 2*q+2*Λ; linarith) r0
      have := mul_nonneg hκ.le r0
      linarith
    · have := h2 g hg
      rw [fil] at this
      linarith
  have sm := sum_le_sum fun g (_ : g ∈ univ) => each g
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at sm
  have rs (S : Finset W) (hS : S ⊆ I) : ∑ g, (R g ∩ S).card = ∑ x ∈ S, rows H D x := by
    unfold rows
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter, inter_comm]
    congr 1; ext x; simp only [mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,(mem_inter.mp h.2).1⟩,fun h => ⟨h.1,mem_inter.mpr ⟨h.2,hS h.1⟩⟩⟩
  have rl (S : Finset W) : (∑ x ∈ S, (rows H D x : ℝ)) ≤ ∑ x ∈ S, (psi H D x : ℝ) := sum_le_sum fun x _ => by
    have := nb_split (H := H) D x
    exact_mod_cast (show rows H D x ≤ nb H D x + mk D x by omega)
  have s1 : ∑ g, ((R g).card : ℝ) ≤ 2 * D.card := by
    have a := rs I subset_rfl
    have : ∀ g, R g ∩ I = R g := fun g => inter_eq_left.mpr inter_subset_right
    simp_rw [this] at a
    have a' : ∑ g, ((R g).card : ℝ) = ∑ x ∈ I, (rows H D x : ℝ) := by exact_mod_cast a
    have b := saved hc D hi (U := ∅) (by simp)
    rw [sum_empty, add_zero] at b
    have b' : ∑ x ∈ I, (psi H D x : ℝ) ≤ 2 * D.card := by exact_mod_cast b
    linarith [rl I]
  have s2 : ∑ g, ((R g ∩ P).card : ℝ) ≤ E + q * P.card := by
    have a : ∑ g, ((R g ∩ P).card : ℝ) = ∑ x ∈ P, (rows H D x : ℝ) := by exact_mod_cast rs P (filter_subset _ _)
    have b := budget hd hc hi dom (S := P) (U := ∅) (filter_subset _ _) (by simp)
    rw [← hq, sum_empty] at b
    linarith [rl P]
  have s3 : ∑ g, (waste H D I g : ℝ) ≤ E := by
    have a : ∑ g, waste H D I g = ∑ v ∈ low H I, mk D v + ∑ x ∈ I, ∑ g, ((closedNbhd H x ∩ layerG D g).card - 1) := by
      unfold waste
      rw [sum_add_distrib, sum_card_inter, sum_comm]
    have b := saved hc D hi (U := low H I) (fun v hv => by
      obtain ⟨-,h1,h2⟩ := mem_filter.mp hv
      unfold load; simp only [h1,ite_false]; omega)
    have c : ∑ x ∈ I, 2 * gamma G + ∑ x ∈ I, ∑ g, ((closedNbhd H x ∩ layerG D g).card - 1) ≤ ∑ x ∈ I, psi H D x + ∑ x ∈ I, rho G := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have := rows_rho hd x; have := nb_split (H := H) D x; unfold psi; omega
    rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul] at c
    have g : gamma H ≤ I.card := gammaSet_le_card dom
    have t : ∑ g, waste H D I g + I.card * (2 * gamma G) ≤ 2 * D.card + I.card * rho G := by omega
    rify at t g
    have := mul_le_mul_of_nonneg_left g q0
    rw [hE]; rw [hq] at this ⊢
    linarith
  have f1 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ 2 * q by linarith)
  have f2 := mul_le_mul_of_nonneg_left s1 hκ.le
  have f3 := mul_le_mul_of_nonneg_left s2 A0
  have f4 := mul_le_mul_of_nonneg_left hPE (mul_nonneg A0 q0)
  have f5 : ∑ g, θ g ≤ 2 * q * E + κ * (2 * D.card) + A * (E + q * P.card) := by linarith
  have f6 := mul_le_mul_of_nonneg_left f5 hκ.le
  change κ * ∑ g, θ g ≤ κ * (2 * q * E + 2 * κ * D.card + A * E) + A * q * E
  linarith

/-- Labels that see few unhelpful rows are rare: a disjoint family of them would exceed the budget. -/
lemma matched {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) (hc : ClawFree H) {I : Finset W}
    (hi : IsIndep H I) (dom : IsDomSet H I) {q E σ : ℝ}
    (hq : q = 2 * gamma G - rho G) (hE : E = 2 * D.card - q * gamma H)
    (O : Finset W) (ho : ∀ u ∈ O, u ∉ I ∧ (closedNbhd H u ∩ I).card = 2 ∧ (ones H D u : ℝ) ≤ σ) :
    ∃ c : ℝ, 0 ≤ c ∧ (rho G - σ) * c ≤ E ∧ ∑ u ∈ O, (mk D u : ℝ) ≤ E + 2 * q * c := by
  classical
  let N := fun u => closedNbhd H u ∩ I
  obtain ⟨M,hM,mx⟩ := (O.powerset.filter fun M => ∀ u ∈ M, ∀ v ∈ M, u ≠ v → Disjoint (N u) (N v)).exists_max_image
    card ⟨∅,by simp⟩
  obtain ⟨mo,dis⟩ := mem_filter.mp hM
  rw [mem_powerset] at mo
  have ind : IsIndep H M := by
    intro u hu v hv e
    obtain ⟨h1,h2,-⟩ := ho u (mo hu)
    obtain ⟨s,s',hne,hp⟩ := card_eq_two.mp h2
    have hs : s ∈ N u := by change s ∈ closedNbhd H u ∩ I; rw [hp]; simp
    have hs' : s' ∈ N u := by change s' ∈ closedNbhd H u ∩ I; rw [hp]; simp
    have dj := disjoint_left.mp (dis u hu v hv e.ne)
    rcases touch hc hi h1 hs hs' hne (mem_closedNbhd.mpr (.inr e)) with h | h
    · exact dj hs (mem_inter.mpr ⟨mem_closedNbhd_comm.mp h,(mem_inter.mp hs).2⟩)
    · exact dj hs' (mem_inter.mpr ⟨mem_closedNbhd_comm.mp h,(mem_inter.mp hs').2⟩)
  obtain ⟨J,mj,ji,jd⟩ := extend H ind
  have b1 := budget hd hc ji jd (S := M) (U := ∅) mj (by simp)
  rw [← hq, sum_empty] at b1
  have low : (2 * gamma G - σ) * M.card ≤ ∑ u ∈ M, (psi H D u : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu => ?_
    have h1 : (2 * gamma G : ℝ) ≤ psi H D u + ones H D u := by exact_mod_cast psi_ones hd u
    have := (ho u (mo hu)).2.2
    linarith
  let Y := M.biUnion N
  have cy : (Y.card : ℝ) ≤ 2 * M.card := by
    have : Y.card ≤ M.card * 2 := card_biUnion_le_card_mul _ _ _ fun u hu => (ho u (mo hu)).2.1.le
    exact_mod_cast this.trans_eq (mul_comm _ _)
  have b2 := budget hd hc hi dom (S := Y) (U := ∅) (biUnion_subset.mpr fun _ _ => inter_subset_right) (by simp)
  rw [← hq, sum_empty] at b2
  have cov : O ⊆ Y.biUnion (closedNbhd H) := by
    intro u hu
    have : ∃ x ∈ N u, x ∈ Y := by
      by_contra hn
      push Not at hn
      have hu2 := (ho u hu).2.1
      have nm : u ∉ M := by
        intro h
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (N u).card by change 0 < (closedNbhd H u ∩ I).card; omega)
        exact hn x hx (mem_biUnion.mpr ⟨u,h,hx⟩)
      have dj {v} (hv : v ∈ M) : Disjoint (N u) (N v) := disjoint_left.mpr fun x h1 h2 => hn x h1 (mem_biUnion.mpr ⟨v,hv,h2⟩)
      have := mx (insert u M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu mo),?_⟩)
      · rw [card_insert_of_notMem nm] at this; omega
      intro a ha b hb hne
      rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1]; exact dj h2
      · rw [h2]; exact (dj h1).symm
      · exact dis a h1 b h2 hne
    obtain ⟨x,h1,h2⟩ := this
    exact mem_biUnion.mpr ⟨x,h2,mem_closedNbhd_comm.mp (mem_inter.mp h1).1⟩
  have so : (∑ u ∈ O, (mk D u : ℝ)) ≤ ∑ x ∈ Y, (psi H D x : ℝ) := by
    have : ∑ u ∈ O, mk D u ≤ ∑ x ∈ Y, psi H D x :=
      (sum_le_sum_of_subset cov).trans ((union_sum _ _ _).trans
        (sum_le_sum fun x _ => by rw [← nb_eq]; exact Nat.le_add_right _ _))
    exact_mod_cast this
  have p : (rho G : ℝ) ≤ gamma G := by exact_mod_cast rho_le G
  have g0 : (0 : ℝ) ≤ gamma G := Nat.cast_nonneg _
  have q0 : 0 ≤ q := by rw [hq]; linarith
  refine ⟨M.card,Nat.cast_nonneg _,?_,?_⟩
  · rw [hE]; rw [hq] at b1 ⊢; linarith
  · have := mul_le_mul_of_nonneg_left cy q0
    rw [hE]; linarith

/-- Marks outside `I` with two light neighbors carry about a quarter of the total. -/
lemma two_mass {D : Finset (V × W)} (hd : IsDomSet (boxProd G H) D) (hc : ClawFree H) {I : Finset W}
    (hi : IsIndep H I) (dom : IsDomSet H I) (L : ℝ) :
    (gamma G * gamma H : ℝ) ≤ D.card + ∑ x ∈ I with L < (psi H D x : ℝ), (psi H D x : ℝ) +
      ∑ u ∈ two H D I L, (mk D u : ℝ) := by
  classical
  let S := I.filter fun x => L < (psi H D x : ℝ)
  have cov : (univ : Finset W) ⊆ (I ∪ low H I) ∪ (S.biUnion (closedNbhd H) ∪ two H D I L) := by
    intro v _
    by_cases h1 : v ∈ I
    · exact mem_union_left _ (mem_union_left _ h1)
    by_cases h2 : (closedNbhd H v ∩ I).card ≤ 1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h1,h2⟩))
    by_cases h3 : ∃ x ∈ closedNbhd H v ∩ I, L < (psi H D x : ℝ)
    · obtain ⟨x,hx,h⟩ := h3
      exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
        ⟨x,mem_filter.mpr ⟨(mem_inter.mp hx).2,h⟩,mem_closedNbhd_comm.mp (mem_inter.mp hx).1⟩))
    · push Not at h3
      have := claw_load hc hi v
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h1,by omega,h3⟩))
  have un (A B : Finset W) : ∑ v ∈ A ∪ B, mk D v ≤ ∑ v ∈ A, mk D v + ∑ v ∈ B, mk D v := by
    have := sum_union_inter (s₁ := A) (s₂ := B) (f := mk D); omega
  have a := sum_le_sum_of_subset (f := mk D) cov
  rw [sum_mk] at a
  have b := un (I ∪ low H I) (S.biUnion (closedNbhd H) ∪ two H D I L)
  have b1 := un I (low H I)
  have b2 := un (S.biUnion (closedNbhd H)) (two H D I L)
  have b3 : ∑ v ∈ S.biUnion (closedNbhd H), mk D v ≤ ∑ x ∈ S, psi H D x :=
    (union_sum _ _ _).trans (sum_le_sum fun x _ => by rw [← nb_eq]; exact Nat.le_add_right _ _)
  have c := saved hc D hi (U := low H I) (fun v hv => by
    obtain ⟨-,h1,h2⟩ := mem_filter.mp hv
    unfold load; simp only [h1,ite_false]; omega)
  have e : I.card * gamma G + ∑ x ∈ I, mk D x ≤ ∑ x ∈ I, psi H D x := by
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun x _ => psi_gamma hd x
  have g := Nat.mul_le_mul_left (gamma G) (gammaSet_le_card dom : gamma H ≤ I.card)
  change gamma G * gamma H ≤ _ at g
  rw [mul_comm (gamma G) I.card] at g
  have t : gamma G * gamma H ≤ D.card + ∑ x ∈ S, psi H D x + ∑ u ∈ two H D I L, mk D u := by
    linarith
  exact_mod_cast t

/-- **A uniform constant above three quarters.** For every claw-free `H` and arbitrary `G`,
`γ(G □ H) ≥ (3/4 + 1/25000) γ(G) γ(H)`. -/
theorem vizing_clawFree_uniform (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (SimpleGraph.boxProd G H).Adj] (hc : ClawFree H) :
    18751 * gamma G * gamma H ≤ 25000 * gamma (SimpleGraph.boxProd G H) := by
  classical
  rw [← gamma_congr (boxProd_eq_mathlib G H)]
  obtain ⟨D,hd,he⟩ := exists_min_cover (boxProd G H) univ
  have he' : gamma (boxProd G H) = D.card := he.symm
  rw [he']
  by_contra hlt
  push Not at hlt
  obtain ⟨I,-,hi,dom⟩ := extend H (J := ∅) (fun _ h => absurd h (notMem_empty _))
  have mpos : 0 < gamma G := by
    rcases Nat.eq_zero_or_pos (gamma G) with h | h
    · rw [h] at hlt; simp at hlt
    · exact h
  have npos : 0 < gamma H := by
    rcases Nat.eq_zero_or_pos (gamma H) with h | h
    · rw [h] at hlt; simp at hlt
    · exact h
  have res := claw_reserve hd hc hi
  have g : gamma H ≤ I.card := gammaSet_le_card dom
  have p := rho_le G
  have r1 : (gamma G + rho G) * gamma H ≤ 2 * D.card := by
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le p
    rw [hy, Nat.add_sub_cancel_left] at res
    rw [hy]
    linarith [Nat.mul_le_mul_left y g]
  have e0 := budget hd hc hi dom (S := ∅) (U := ∅) (empty_subset _) (by simp)
  simp only [sum_empty, card_empty, Nat.cast_zero, mul_zero, add_zero, zero_add] at e0
  let m : ℝ := gamma G
  let n : ℝ := gamma H
  let d : ℝ := D.card
  let q : ℝ := 2 * m - rho G
  let E : ℝ := 2 * d - q * n
  have m0 : 0 < m := Nat.cast_pos.mpr mpos
  have n0 : 0 < n := Nat.cast_pos.mpr npos
  have hlt' : 25000 * d < 18751 * m * n := by simp only [m, n, d]; exact_mod_cast hlt
  have r1' : (m + rho G) * n ≤ 2 * d := by simp only [m, n, d]; exact_mod_cast r1
  have E0 : 0 ≤ E := by simp only [E, q]; linarith
  have q1 : q ≤ 150008/100000 * m := by
    have : q * n ≤ 150008/100000 * m * n := by simp only [E] at E0; linarith
    exact le_of_mul_le_mul_right this n0
  have q0 : 0 ≤ q := by
    have : (rho G : ℝ) ≤ m := by simp only [m]; exact_mod_cast p
    simp only [q]; linarith
  have E1 : E ≤ 16/100000 * (m * n) := by simp only [E, q]; linarith
  let Λ : ℝ := 158/100 * m
  have Λ0 : 0 ≤ Λ := by positivity
  -- heavy labels
  have mass := two_mass hd hc hi dom Λ
  have heavy : ∑ x ∈ I with Λ < (psi H D x : ℝ), (psi H D x : ℝ) ≤ 198/10 * E := by
    let S := I.filter fun x => Λ < (psi H D x : ℝ)
    have a := budget hd hc hi dom (S := S) (U := ∅) (filter_subset _ _) (by simp)
    rw [sum_empty] at a
    have a' : ∑ x ∈ S, (psi H D x : ℝ) ≤ E + q * S.card := by simp only [E, q, m, n, d]; linarith
    have b : Λ * S.card ≤ ∑ x ∈ S, (psi H D x : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    have c := mul_le_mul_of_nonneg_right q1 (Nat.cast_nonneg (α := ℝ) S.card)
    have b' : 158/100 * (m * S.card) ≤ ∑ x ∈ S, (psi H D x : ℝ) := by
      simp only [Λ] at b; linarith
    change ∑ x ∈ S, (psi H D x : ℝ) ≤ _
    linarith
  -- unhelpful rows
  let O := two H D I Λ
  let Θ : ℝ := ∑ g, (val H D O g : ℝ)
  have vals : Θ ≤ m * (305 * E + d / 16) := by
    have a := values hd hc hi dom (Λ := Λ) (κ := m / 32) (q := q) (E := E) Λ0 (by positivity) rfl rfl
    change m / 32 * Θ ≤ m / 32 * (2 * q * E + 2 * (m / 32) * d + (2 * q + 2 * Λ) * E) + (2 * q + 2 * Λ) * q * E at a
    have b1 : (2 * q + 2 * Λ) * q ≤ 6161/1000 * m * (150008/100000 * m) :=
      mul_le_mul (by simp only [Λ]; linarith) q1 q0 (by positivity)
    have b2 := mul_le_mul_of_nonneg_right b1 E0
    have b3 := mul_le_mul_of_nonneg_right q1 E0
    have b4 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ m / 32 by positivity)
    have c : m / 32 * Θ ≤ m / 32 * (m * (305 * E + d / 16)) := by
      have : 0 ≤ m * m * E := by positivity
      simp only [Λ] at a b2
      nlinarith
    exact le_of_mul_le_mul_left c (by positivity)
  let O' := O.filter fun u => (ones H D u : ℝ) ≤ 46/100 * m
  obtain ⟨c,c0,c1,c2⟩ := matched hd hc hi dom (q := q) (E := E) (σ := 46/100 * m) rfl rfl O' (fun u hu => by
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    obtain ⟨-,h3,h4,-⟩ := mem_filter.mp h1
    exact ⟨h3,h4,h2⟩)
  have few : ∑ u ∈ O', (mk D u : ℝ) ≤ 77 * E := by
    have a : 3992/100000 * (m * c) ≤ E := by
      have : 3992/100000 * m ≤ rho G - 46/100 * m := by simp only [q] at q1; linarith
      linarith [mul_le_mul_of_nonneg_right this c0]
    have b := mul_le_mul_of_nonneg_right q1 c0
    linarith
  have rest : 46/100 * m * (∑ u ∈ O, (mk D u : ℝ) - ∑ u ∈ O', (mk D u : ℝ)) ≤ Θ := by
    have a : Θ = ∑ u ∈ O, (mk D u : ℝ) * ones H D u := by
      have : ∑ g, val H D O g = ∑ u ∈ O, mk D u * ones H D u := by
        unfold val ones
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      simp only [Θ]; exact_mod_cast this
    rw [a, sum_filter, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun u _ => ?_
    have t0 : (0 : ℝ) ≤ mk D u := Nat.cast_nonneg _
    split_ifs with h
    · rw [sub_self, mul_zero]; positivity
    · rw [sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le t0
  have fin : 46/100 * (∑ u ∈ O, (mk D u : ℝ) - ∑ u ∈ O', (mk D u : ℝ)) ≤ 305 * E + d / 16 := by
    apply le_of_mul_le_mul_left _ m0
    linarith
  change m * n ≤ d + _ + ∑ u ∈ O, (mk D u : ℝ) at mass
  have : 0 < m * n := by positivity
  linarith

/-- Line graphs are claw-free. -/
lemma lineGraph_clawFree {X : Type*} [Fintype X] [DecidableEq X] (F : SimpleGraph X) [DecidableRel F.Adj]
    [DecidableRel F.lineGraph.Adj] : ClawFree F.lineGraph := by
  intro c x y z hx hy hz h1 h2 h3
  obtain ⟨a,b,-,hc⟩ := FairCert.edge_form c
  have en {e : F.edgeSet} (h : F.lineGraph.Adj c e) : a ∈ (e.val : Sym2 X) ∨ b ∈ (e.val : Sym2 X) := by
    obtain ⟨_,v,hv,he⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
    rw [hc, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact .inl he
    · exact .inr he
  have j {e f : F.edgeSet} {v : X} (n : e ≠ f) (p : v ∈ (e.val : Sym2 X)) (q : v ∈ (f.val : Sym2 X)) :
      F.lineGraph.Adj e f := SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨n,v,p,q⟩
  rcases en hx with p | p <;> rcases en hy with q | q <;> rcases en hz with r | r
  · exact .inl (j h1 p q)
  · exact .inl (j h1 p q)
  · exact .inr (.inl (j h2 p r))
  · exact .inr (.inr (j h3 q r))
  · exact .inr (.inr (j h3 q r))
  · exact .inr (.inl (j h2 p r))
  · exact .inl (j h1 p q)
  · exact .inl (j h1 p q)

/-- The uniform constant for the line graph of an arbitrary finite graph. -/
theorem vizing_lineGraph_uniform {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : SimpleGraph X) [DecidableRel F.Adj] [DecidableRel F.lineGraph.Adj]
    [DecidableRel (SimpleGraph.boxProd G F.lineGraph).Adj] :
    18751 * gamma G * gamma F.lineGraph ≤ 25000 * gamma (SimpleGraph.boxProd G F.lineGraph) :=
  vizing_clawFree_uniform G F.lineGraph (lineGraph_clawFree F)

end Vizing.Boost

#print axioms Vizing.Boost.vizing_clawFree_uniform
#print axioms Vizing.Boost.vizing_lineGraph_uniform
