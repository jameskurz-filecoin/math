module
public import TSP.Graph

@[expose] public section
noncomputable section
open Finset
namespace TSP.Theta

/-- Segment counts in an arm. Every pair bounds a proper interval. -/
def Arm {n : ℕ} (x : Fin n → ℕ) :=
  ∀ i j, i ≠ j → 0 < x i + x j ∧ Even (x i + x j)

theorem armBound {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℕ} (h : Arm x) :
    n ≤ ∑ i, x i := by
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨i,hi⟩ := hz
    have h2 : ∑ _j ∈ univ.erase i, 2 ≤ ∑ j ∈ univ.erase i, x j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hp,he⟩ := h j i (mem_erase.mp hj).1
      rw [Nat.even_iff] at he
      omega
    simp [card_erase_of_mem] at h2
    rw [← add_sum_erase _ x (mem_univ i)]
    omega
  push Not at hz
  simpa using (sum_le_sum (s := univ) (f := fun _ => 1) (g := x)
    (fun i _ => Nat.one_le_iff_ne_zero.mpr (hz i)))

theorem evenBound {n : ℕ} {x : Fin n → ℕ} (h : Arm x) {a} (ha : Even (x a)) :
    2*n ≤ (∑ i, x i) + 2 := by
  have he (i) : Even (x i) := by
    by_cases eq : i = a
    · exact eq ▸ ha
    have := (h i a eq).2
    rw [Nat.even_iff] at this ha ⊢
    omega
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨i,hi⟩ := hz
    have h2 : ∑ _j ∈ univ.erase i, 2 ≤ ∑ j ∈ univ.erase i, x j := by
      apply sum_le_sum
      intro j hj
      have hp := (h j i (mem_erase.mp hj).1).1
      have hj' := he j
      rw [Nat.even_iff] at hj'
      omega
    simp [card_erase_of_mem] at h2
    rw [← add_sum_erase _ x (mem_univ i)]
    omega
  push Not at hz
  have b : ∑ _ : Fin n, 2 ≤ ∑ i, x i := by
    apply sum_le_sum; intro i _
    have h' := he i
    rw [Nat.even_iff] at h'
    have := hz i
    omega
  simp at b
  omega

theorem price {n : ℕ} (hn : 2 ≤ n) (x : Fin 3 → Fin n → ℕ) (h : ∀ i, Arm (x i))
    (a : Fin n) (hub : Even (∑ i, x i a)) :
    4*n ≤ (∑ i, ∑ j, x i j) + 2 := by
  have h0 := armBound hn (h 0)
  have h1 := armBound hn (h 1)
  have h2 := armBound hn (h 2)
  have e0 := @evenBound n (x 0) (h 0) a
  have e1 := @evenBound n (x 1) (h 1) a
  have e2 := @evenBound n (x 2) (h 2) a
  rw [Nat.even_iff,Fin.sum_univ_three] at hub
  rw [Fin.sum_univ_three]
  simp only [Nat.even_iff] at e0 e1 e2
  omega

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph V E} {n : ℕ}

/-- Intervals are certified by cuts. The two edges within a segment are
distinct, but a hub edge can belong to two different arms. -/
structure Chains (G : Graph V E) (n : ℕ) where
  size : 2 ≤ n
  seg : Fin 3 → Fin n → Finset E
  two : ∀ i j, (seg i j).card = 2
  intervals : ∀ i j k, j ≠ k → Disjoint (seg i j) (seg i k) ∧
    ∃ S, Proper S ∧ G.cut S = seg i j ∪ seg i k
  first : Fin n
  hub : ∀ e, Even (∑ i : Fin 3, if e ∈ seg i first then 1 else 0 : ℕ)

namespace Chains
variable (D : Chains G n)
def weights (e : E) : ℝ := ∑ i, ∑ j, bit (D.seg i j) e

theorem formula (x : E → ℝ) :
    cost D.weights x = ∑ i, ∑ j, ∑ e ∈ D.seg i j, x e := by
  unfold cost weights
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  simp [bit,ite_mul]

theorem lp : cost D.weights half = 3 * (n:ℝ) := by
  rw [D.formula]
  simp [half,D.two]

theorem lower {H : E → ℕ} (h : G.Tour H) :
    4*(n:ℝ) ≤ cost D.weights (fun e => ↑(H e)) + 2 := by
  let x := fun i j => ∑ e ∈ D.seg i j, H e
  have ha (i) : Arm (x i) := by
    intro j k hjk
    obtain ⟨hd,S,hs,hS⟩ := D.intervals i j k hjk
    have hc := h S hs
    rw [hS,sum_union hd] at hc
    exact hc
  have hh : Even (∑ i, x i D.first) := by
    unfold x
    have he (i) : (∑ e ∈ D.seg i D.first, H e) =
        ∑ e, (if e ∈ D.seg i D.first then 1 else 0) * H e := by
      simp [ite_mul]
    simp_rw [he]
    rw [sum_comm]
    apply even_sum
    intro e _
    rw [← sum_mul]
    exact (D.hub e).mul_right _
  rw [D.formula]
  exact_mod_cast price D.size x ha D.first hh

theorem obstruction (D : Chains G 6) {H : E → ℕ} (h : G.Tour H) :
    7/6 * cost D.weights half < cost D.weights (fun e => ↑(H e)) := by
  rw [D.lp]
  have := D.lower h
  norm_num at this ⊢
  linarith

end Chains
end TSP.Theta

namespace TSP.Theta.Diamonds
abbrev V := Fin 3 × Fin 13
abbrev E := Fin 3 × Fin 26

-- At offsets 0 and 6 the diamond has left port 0, four outside
-- edges 1,2,3,4, diagonal 5 and right port 6. Edges 24,25 are hubs.
def pairs : Fin 26 → Fin 13 × Fin 13 :=
  ![(0,1),(0,2),(1,2),(1,3),(1,5),(3,5),(2,4),(2,5),(4,5),(3,4),(3,6),(4,6),
    (6,7),(6,8),(7,8),(7,9),(7,11),(9,11),(8,10),(8,11),(10,11),(9,10),(9,12),(10,12),
    (0,0),(12,12)]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def graph : Graph V E where
  a e := (e.1,(pairs e.2).1)
  b e := (if e.2.val < 24 then e.1 else e.1+1,(pairs e.2).2)
  loopless := by decide +kernel

def seg (i : Fin 3) : Fin 6 → Finset E :=
  ![{(i,24),(i+2,24)}, {(i,0),(i,1)}, {(i,10),(i,11)},
    {(i,12),(i,13)}, {(i,22),(i,23)}, {(i,25),(i+2,25)}]

def level : Fin 13 → Fin 6 := ![0,1,1,1,1,1,2,3,3,3,3,3,4]

def mid (i : Fin 3) (j k : Fin 6) (v : V) :=
  v.1 = i ∧ (decide (level v.2 < j) ≠ decide (level v.2 < k))

instance (i : Fin 3) (j k : Fin 6) (v : V) : Decidable (mid i j k v) := by
  unfold mid; infer_instance

def shore (i : Fin 3) (j k : Fin 6) := Finset.univ.filter (mid i j k)

theorem boundaries : ∀ (i : Fin 3) (j k : Fin 6), j ≠ k →
    ∀ e : E, (¬ (mid i j k (graph.a e) ↔ mid i j k (graph.b e))) ↔
      e ∈ seg i j ∨ e ∈ seg i k := by decide +kernel

def witness : Chains graph 6 where
  size := by decide
  seg := seg
  two := by decide +kernel
  intervals := by
    have hd : ∀ i j k, j ≠ k → ∀ e, e ∈ seg i j → e ∉ seg i k := by decide +kernel
    intro i j k h
    have hc : graph.cut (shore i j k) = seg i j ∪ seg i k := by
      ext e; simpa [Graph.cut,shore] using boundaries i j k h e
    have hn : (graph.cut (shore i j k)).Nonempty := by
      have hp : ∀ i j, (seg i j).Nonempty := by decide +kernel
      rw [hc]; exact (hp i j).inl
    obtain ⟨e,he⟩ := hn
    have hx := (Finset.mem_filter.mp he).2
    refine ⟨Finset.disjoint_left.mpr (hd i j k h),shore i j k,⟨?_,?_⟩,hc⟩
    · by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty.mp h'] at hx; simp at hx
    · intro h'; rw [h'] at hx; simp at hx
  first := 0
  hub := by decide +kernel

theorem noSevenSixths {H : E → ℕ} (h : graph.Tour H) :
    7/6 * cost witness.weights half < cost witness.weights (fun e => ↑(H e)) :=
  witness.obstruction h

end TSP.Theta.Diamonds

namespace TSP.Theta.Diamonds
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Order the two forward arms between hubs 0 and 17, then follow
-- the third arm backwards. Every vertex other than 0 has an entrance
-- from below and an exit to a larger vertex or back to 0.
def ends : Fin 3 → Fin 13 → Fin 26 × Fin 26 :=
  ![![(0,1),(1,2),(1,3),(2,4),(3,4),(2,3),(4,5),
      (5,6),(5,7),(6,8),(7,8),(6,7),(8,17)],
    ![(0,9),(9,10),(9,11),(10,12),(11,12),(10,11),(12,13),
      (13,14),(13,15),(14,16),(15,16),(14,15),(16,17)],
    ![(25,0),(23,25),(24,25),(22,23),(22,24),(23,24),(21,22),
      (19,21),(20,21),(18,19),(18,20),(19,20),(17,18)]]

def base : Graph (Fin 26) V where
  a e := (ends e.1 e.2).1
  b e := (ends e.1 e.2).2
  loopless := by decide +kernel

theorem cubic : ∀ v, (base.starAt v).card = 3 := by decide +kernel

def Same {A B : Type} (G : Graph A B) (e f : B) :=
  (G.a e = G.a f ∧ G.b e = G.b f) ∨ (G.a e = G.b f ∧ G.b e = G.a f)

instance {A B : Type} [DecidableEq A] (G : Graph A B) (e f : B) :
    Decidable (Same G e f) := by unfold Same; infer_instance

theorem simpleBase : ∀ e f, Same base e f → e = f := by decide +kernel
theorem simpleLine : ∀ e f, Same graph e f → e = f := by decide +kernel

def meet (x y : V) :=
  base.a x = base.a y ∨ base.a x = base.b y ∨ base.b x = base.a y ∨ base.b x = base.b y

instance (x y : V) : Decidable (meet x y) := by unfold meet; infer_instance

theorem isLine : ∀ x y : V, x ≠ y →
    (meet x y ↔ ∃ e : E, (graph.a e = x ∧ graph.b e = y) ∨
      (graph.a e = y ∧ graph.b e = x)) := by decide +kernel

private theorem away (S : Finset (Fin 26)) (h : S.Nonempty) (h0 : 0 ∉ S) :
    2 ≤ (base.cut S).card := by
  have incoming : ∀ v : Fin 26, v ≠ 0 → ∃ e, base.b e = v ∧ base.a e < v := by
    decide +kernel
  have outgoing : ∀ v : Fin 26, v ≠ 0 → ∃ e, base.a e = v ∧
      (v < base.b e ∨ base.b e = 0) := by decide +kernel
  obtain ⟨x,hx,hx'⟩ := incoming (S.min' h) (fun he => h0 (he ▸ S.min'_mem h))
  obtain ⟨y,hy,hy'⟩ := outgoing (S.max' h) (fun he => h0 (he ▸ S.max'_mem h))
  have xu : base.a x ∉ S := fun ha => (not_lt_of_ge (S.min'_le _ ha)) hx'
  have yu : base.b y ∉ S := by
    intro ha
    rcases hy' with hl|hz
    · exact not_lt_of_ge (S.le_max' _ ha) hl
    · exact h0 (hz ▸ ha)
  have xi : base.b x ∈ S := hx.symm ▸ S.min'_mem h
  have yi : base.a y ∈ S := hy.symm ▸ S.max'_mem h
  have ne : x ≠ y := fun he => xu (he.symm ▸ yi)
  apply Finset.one_lt_card.mpr
  exact ⟨x,by simp [Graph.cut,xu,xi],y,by simp [Graph.cut,yu,yi],ne⟩

theorem bridgeless : ∀ S, Proper S → 2 ≤ (base.cut S).card := by
  intro S hs
  by_cases h0 : 0 ∈ S
  · rw [← base.cut_compl]
    apply away _ _ (by simp [h0])
    by_contra hn
    exact hs.2 (eq_univ_of_forall fun x => by
      by_contra hx; exact hn ⟨x,mem_compl.mpr hx⟩)
  exact away _ hs.1 h0

theorem nonnegative (e) : 0 ≤ witness.weights e := by
  unfold Chains.weights bit
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem metricPrices {H : E → ℕ} (h : graph.Tour H) :
    16 * cost witness.weights half + 39 = 327 ∧
    391 ≤ 16 * cost witness.weights (fun e => ↑(H e)) + 39 ∧
    (7:ℝ)/6 * 327 < 391 := by
  have := witness.lower h
  rw [witness.lp]
  norm_num at this ⊢
  linarith

end TSP.Theta.Diamonds
