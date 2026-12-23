module
public import Vizing.Product

/-! Demand two against demand one. Singles of a two-dominating function are
thinned by an independent set, or by the classes of a colouring, of the
witness hypergraph. The demand-one product bound is a hypothesis here. -/
@[expose] public section
namespace Vizing.ThreeColor
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {F : V → ℕ}

def ones (F : V → ℕ) : Finset V := univ.filter fun v => F v = 1
def twos (F : V → ℕ) : Finset V := univ.filter fun v => 2 ≤ F v

/-- The hyperedge at `x`, used only when `x` sees no double. -/
def seen (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → ℕ) (x : V) : Finset V :=
  closedNbhd G x ∩ ones F

def Bare (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → ℕ) (x : V) : Prop :=
  ∀ v ∈ closedNbhd G x, F v < 2

/-- `I` consists of singles and contains no hyperedge. -/
def Free (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → ℕ) (I : Finset V) : Prop :=
  I ⊆ ones F ∧ ∀ x, Bare G F x → ¬ seen G F x ⊆ I

omit [DecidableEq V] in
lemma disj (F : V → ℕ) : Disjoint (ones F) (twos F) := by
  rw [disjoint_left]
  intro v h k
  simp only [ones,twos,mem_filter,mem_univ,true_and] at h k
  omega

omit [DecidableEq V] in
lemma mass_ge (F : V → ℕ) : (ones F).card + 2 * (twos F).card ≤ ∑ v, F v := by
  have h : ∀ v, (if F v = 1 then 1 else 0) + 2 * (if 2 ≤ F v then 1 else 0) ≤ F v := by
    intro v; split_ifs <;> omega
  have := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => h v
  rwa [sum_add_distrib,← mul_sum,← card_filter,← card_filter] at this

omit [DecidableEq V] in
lemma mass_eq (h : ∀ v, F v ≤ 2) : ∑ v, F v = (ones F).card + 2 * (twos F).card := by
  have e : ∀ v, F v = (if F v = 1 then 1 else 0) + 2 * (if 2 ≤ F v then 1 else 0) := by
    intro v; have := h v; split_ifs <;> omega
  rw [sum_congr rfl fun v _ => e v,sum_add_distrib,← mul_sum,← card_filter,← card_filter]
  rfl

lemma seen_card (hf : Demand G 2 F) {x : V} (hx : Bare G F x) : 2 ≤ (seen G F x).card := by
  have e : ∑ v ∈ closedNbhd G x, F v = (seen G F x).card := by
    rw [seen,ones,← filter_mem_eq_inter,card_filter]
    apply sum_congr rfl
    intro v hv
    have := hx v hv
    simp only [mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  exact e ▸ hf x

lemma dominate {T : Finset V} (hd : twos F ⊆ T)
    (h : ∀ x, Bare G F x → ∃ v ∈ seen G F x, v ∈ T) : gamma G ≤ T.card := by
  apply gammaSet_le_card
  intro x _
  by_cases hx : Bare G F x
  · obtain ⟨v,hv,ht⟩ := h x hx
    exact mem_closedNbhdSet.mpr ⟨v,ht,mem_closedNbhd_comm.mp (mem_inter.mp hv).1⟩
  · simp only [Bare,not_forall,not_lt] at hx
    obtain ⟨v,hv,h2⟩ := hx
    exact mem_closedNbhdSet.mpr ⟨v,hd (by simp [twos,h2]),mem_closedNbhd_comm.mp hv⟩

/-- Independent-set inequality. No hypothesis on demand is needed: `Free`
already forces every bare hyperedge to survive. -/
theorem free_bound {I : Finset V} (hi : Free G F I) :
    gamma G + I.card + (twos F).card ≤ ∑ v, F v := by
  have h := dominate (G := G) (F := F) (T := twos F ∪ (ones F \ I)) subset_union_left (by
    intro x hx
    obtain ⟨v,hv,hn⟩ := not_subset.mp (hi.2 x hx)
    exact ⟨v,hv,mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hn⟩)⟩)
  have c := card_union_le (twos F) (ones F \ I)
  have s := card_sdiff_add_card_eq_card hi.1
  have := mass_ge F
  omega

/-- Conversely a dominating set between the doubles and the support has a
free complement, and the count is exact. Maximizing over free sets is the
same as minimizing over such dominating sets. -/
theorem free_exact (h2 : ∀ v, F v ≤ 2) {T : Finset V} (hc : IsDomSet G T)
    (hd : twos F ⊆ T) (hs : T ⊆ ones F ∪ twos F) :
    Free G F (ones F \ T) ∧ T.card + (ones F \ T).card + (twos F).card = ∑ v, F v := by
  refine ⟨⟨sdiff_subset,?_⟩,?_⟩
  · intro x hx hsub
    obtain ⟨v,hv,hn⟩ := mem_closedNbhdSet.mp (hc (mem_univ x))
    have hn' := mem_closedNbhd_comm.mp hn
    rcases mem_union.mp (hs hv) with h | h
    · exact (mem_sdiff.mp (hsub (mem_inter.mpr ⟨hn',h⟩))).2 hv
    · have := hx v hn'
      simp only [twos,mem_filter,mem_univ,true_and] at h
      omega
  · have e : T ∪ (ones F \ T) = ones F ∪ twos F := by
      ext v
      simp only [mem_union,mem_sdiff]
      have a := @hd v
      have b := @hs v
      simp only [mem_union] at b
      tauto
    have c := card_union_of_disjoint (disjoint_sdiff (s := T) (t := ones F))
    rw [e,card_union_of_disjoint (disj F)] at c
    rw [mass_eq h2]
    omega

/-- A packing of singles is free. -/
theorem packing_free (hf : Demand G 2 F) {I : Finset V} (hi : I ⊆ ones F)
    (hp : IsPacking G I) : Free G F I := by
  refine ⟨hi,fun x hx hs => ?_⟩
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (seen_card hf hx)
  exact disjoint_left.mp (hp u (hs hu) v (hs hv) ne)
    (mem_closedNbhd_comm.mp (mem_inter.mp hu).1) (mem_closedNbhd_comm.mp (mem_inter.mp hv).1)

/-- In a maximal free set every other single is tied to it by one hyperedge,
so all singles lie within distance two of the free set. -/
theorem maximal_local (hf : Demand G 2 F) {I : Finset V} (hi : Free G F I)
    (hm : ∀ v ∈ ones F, v ∉ I → ¬ Free G F (insert v I)) {v : V}
    (hv : v ∈ ones F) (hn : v ∉ I) :
    ∃ x, v ∈ closedNbhd G x ∧ seen G F x ⊆ insert v I ∧ ∃ u ∈ I, u ∈ closedNbhd G x := by
  have h := hm v hv hn
  simp only [Free,not_and,not_forall,not_not] at h
  obtain ⟨x,hx,hs⟩ := h (insert_subset hv hi.1)
  have hvx : v ∈ seen G F x := by
    by_contra hne
    exact hi.2 x hx fun u hu => (mem_insert.mp (hs hu)).resolve_left fun e => hne (e ▸ hu)
  refine ⟨x,(mem_inter.mp hvx).1,hs,?_⟩
  obtain ⟨u,hu,ne⟩ := exists_mem_ne (seen_card hf hx) v
  exact ⟨u,(mem_insert.mp (hs hu)).resolve_left ne,(mem_inter.mp hu).1⟩

/-- `c` colours the singles off `P` without a monochromatic hyperedge. -/
def Colours (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → ℕ) {q : ℕ}
    (P : Finset V) (c : V → Fin q) : Prop :=
  P ⊆ ones F ∧ ∀ x, Bare G F x → ∀ j, ∃ v ∈ seen G F x, v ∈ P ∨ c v ≠ j

/-- The q-colour reduction from demand two to demand one. -/
theorem colour_bound {q : ℕ} (hq : 2 ≤ q) {P : Finset V} {c : V → Fin q}
    (h : Colours G F P c) :
    q * gamma G + (q-2) * (twos F).card ≤ (q-1) * (∑ v, F v) + P.card := by
  let R := ones F \ P
  let A := fun j => (twos F ∪ P) ∪ R.filter fun v => c v ≠ j
  have ha (j) : gamma G ≤ (A j).card := by
    apply dominate (fun v hv => mem_union_left _ (mem_union_left _ hv))
    intro x hx
    obtain ⟨v,hv,hc⟩ := h.2 x hx j
    refine ⟨v,hv,?_⟩
    by_cases hp : v ∈ P
    · exact mem_union_left _ (mem_union_right _ hp)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hp⟩,hc.resolve_left hp⟩)
  have hb (j) : (A j).card ≤ (twos F).card + P.card + (R.filter fun v => c v ≠ j).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hr : ∑ j, (R.filter fun v => c v ≠ j).card = (q-1) * R.card := by
    simp only [card_filter]
    rw [sum_comm]
    have e (v) : (∑ j : Fin q, if c v ≠ j then 1 else 0) = q-1 := by
      rw [← card_filter,filter_ne]
      simp
    simp only [e,sum_const,smul_eq_mul]
    ring
  have s := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin q))) => (ha j).trans (hb j)
  rw [sum_add_distrib,hr] at s
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at s
  have t : R.card + P.card = (ones F).card := card_sdiff_add_card_eq_card h.1
  have u := Nat.mul_le_mul_left (q-1) (mass_ge F)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [show 2+r-1 = r+1 by omega,show 2+r-2 = r by omega] at *
  rw [← t] at u
  nlinarith only [s,u]

/-- Every pair of the clique `Q` is an exact bare hyperedge. -/
def Clique (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → ℕ) (Q : Finset V) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ∃ x, Bare G F x ∧ seen G F x = {u,v}

theorem clique_free {Q I : Finset V} (hq : Clique G F Q) (hi : Free G F I) :
    (Q ∩ I).card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  by_contra ne
  obtain ⟨x,hx,e⟩ := hq u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 ne
  apply hi.2 x hx
  rw [e]
  simp [insert_subset_iff,(mem_inter.mp hu).2,(mem_inter.mp hv).2]

theorem clique_colour {q : ℕ} {Q P : Finset V} {c : V → Fin q}
    (hq : Clique G F Q) (h : Colours G F P c) : (Q \ P).card ≤ q := by
  have inj : Set.InjOn c (Q \ P : Finset V) := by
    intro u hu v hv e
    by_contra ne
    obtain ⟨hu,pu⟩ := mem_sdiff.mp hu
    obtain ⟨hv,pv⟩ := mem_sdiff.mp hv
    obtain ⟨x,hx,ee⟩ := hq u hu v hv ne
    obtain ⟨w,hw,hc⟩ := h.2 x hx (c u)
    rw [ee,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hc.elim pu fun k => k rfl
    · exact hc.elim pv fun k => k e.symm
  simpa using card_le_card_of_injOn c (fun _ _ => mem_univ _) inj

section Product
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable (K : SimpleGraph A) (H : SimpleGraph B)
    [DecidableRel K.Adj] [DecidableRel H.Adj] [DecidableRel (K □ H).Adj]

/-- A demand-one coefficient `a/b` and a free set paying for the rest. -/
theorem two_of_free {a b : ℕ} (hb : 0 < b)
    (hv : a * (gamma K * gamma H) ≤ b * gamma (K □ H))
    {F : A × B → ℕ} {I : Finset (A × B)} (hi : Free (K □ H) F I)
    (hp : b * (gamma K * gamma H) ≤ a * (gamma K * gamma H) + b * (I.card + (twos F).card)) :
    gamma K * gamma H ≤ ∑ x, F x := by
  apply le_of_mul_le_mul_left _ hb
  have := Nat.mul_le_mul_left b (free_bound hi)
  nlinarith only [this,hp,hv]

/-- Three colours. With coefficient .7006 the hypothesis allows
`P` up to `.1018 * gamma K * gamma H + |twos F|`. -/
theorem two_of_three_colours {a b : ℕ} (hb : 0 < b)
    (hv : a * (gamma K * gamma H) ≤ b * gamma (K □ H))
    {F : A × B → ℕ} {P : Finset (A × B)} {c : A × B → Fin 3}
    (h : Colours (K □ H) F P c)
    (hp : 2*b * (gamma K * gamma H) + b * P.card ≤
      3*a * (gamma K * gamma H) + b * (twos F).card) :
    gamma K * gamma H ≤ ∑ x, F x := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by omega)
  have := Nat.mul_le_mul_left b (colour_bound (by norm_num) h)
  norm_num at this
  nlinarith only [this,hp,hv]

/-- Under the demand-one conjecture for this pair, demand two has a surplus. -/
theorem surplus_of_vizing (hv : gamma K * gamma H ≤ gamma (K □ H))
    {F : A × B → ℕ} {I : Finset (A × B)} (hi : Free (K □ H) F I) :
    gamma K * gamma H + I.card + (twos F).card ≤ ∑ x, F x := by
  have := free_bound hi
  omega

/-- The free-set criterion at the coefficient .7006, for one function. -/
theorem two_of_free_7006 (hv : 3503 * (gamma K * gamma H) ≤ 5000 * gamma (K □ H))
    {F : A × B → ℕ} {I : Finset (A × B)} (hi : Free (K □ H) F I)
    (hp : 1497 * (gamma K * gamma H) ≤ 5000 * (I.card + (twos F).card)) :
    gamma K * gamma H ≤ ∑ x, F x :=
  two_of_free K H (by norm_num) hv hi (by omega)

/-- The three-colour criterion at .7006. -/
theorem two_of_three_colours_7006
    (hv : 3503 * (gamma K * gamma H) ≤ 5000 * gamma (K □ H))
    {F : A × B → ℕ} {P : Finset (A × B)} {c : A × B → Fin 3}
    (h : Colours (K □ H) F P c)
    (hp : 5000 * P.card ≤ 509 * (gamma K * gamma H) + 5000 * (twos F).card) :
    gamma K * gamma H ≤ ∑ x, F x :=
  two_of_three_colours K H (by norm_num) hv h (by omega)

/-- What a failure of demand two would have to look like: every free set
and the doubles together are smaller than `.2994 * gamma K * gamma H`. -/
theorem counterexample_7006
    (hv : 3503 * (gamma K * gamma H) ≤ 5000 * gamma (K □ H))
    {F : A × B → ℕ} (hn : ∑ x, F x < gamma K * gamma H)
    {I : Finset (A × B)} (hi : Free (K □ H) F I) :
    5000 * (I.card + (twos F).card) < 1497 * (gamma K * gamma H) := by
  by_contra! hp
  exact absurd (two_of_free_7006 K H hv hi hp) (by omega)

/-- If each two-function either is heavy or has a large free set, the
integer-domination bound follows for the pair. -/
theorem bhk_two_of_dichotomy
    (hv : 3503 * (gamma K * gamma H) ≤ 5000 * gamma (K □ H))
    (h : ∀ F : A × B → ℕ, Demand (K □ H) 2 F → (∀ x, F x ≤ 2) →
      gamma K * gamma H ≤ ∑ x, F x ∨ ∃ I, Free (K □ H) F I ∧
        1497 * (gamma K * gamma H) ≤ 5000 * (I.card + (twos F).card)) :
    gamma K * gamma H ≤ gamma_k (K □ H) 2 := by
  obtain ⟨F,hf,h2,he⟩ := attain (K □ H) 2
  rw [← he]
  rcases h F hf h2 with h | ⟨I,hi,hp⟩
  · exact h
  · exact two_of_free_7006 K H hv hi hp
end Product
end Vizing.ThreeColor
