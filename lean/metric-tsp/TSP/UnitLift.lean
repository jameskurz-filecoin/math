module
public import TSP.Graph

/-!
# Round 14: unit-edge (digon) lifting and Hamiltonian decompositions

A half-integral planar point is a quartic multigraph in which a unit edge is a
digon: two parallel half-edges `p q`.  Contracting the digon gives a quartic
graph `G'` with a vertex `r`.  This file proves, with no planarity input:

* `Split.lift_tour`: every tour `H'` of `G'` lifts to a tour of `G` that agrees
  with `H'` off the digon and uses the digon `d ≤ 2` times, with `d = 1` exactly
  when `H'` meets the `p`-side of `r` an odd number of times.
* `Split.fourThirds`: if a law of tours of `G'` has every load at most `2/3`
  and meets the `p`-side oddly with probability at least `2/3`, then `G` has the
  all-cost `4/3` bound.  For Hamiltonian cycles of `G'` "odd" means that the
  cycle crosses from the `p`-side to the `q`-side at `r`.
* `hamDecomp_gap`: two complementary simple tours (a Hamiltonian decomposition)
  give integrality gap one for the half vector.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
open Finset
namespace TSP.UnitLift

variable {V V' E' : Type} [Fintype V] [Fintype V'] [Fintype E']
  [DecidableEq V] [DecidableEq V'] [DecidableEq E']

/-- `G` is obtained from `G'` by splitting the vertex `φ p = φ q` into `p` and `q`
and joining them by the two parallel edges `inr false`, `inr true`. -/
structure Split (V : Type) (G' : Graph V' E') where
  G : Graph V (E' ⊕ Bool)
  φ : V → V'
  p : V
  q : V
  hpq : p ≠ q
  same : φ p = φ q
  surj : Function.Surjective φ
  fib : ∀ x y, φ x = φ y → x = y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)
  ea : ∀ e, φ (G.a (Sum.inl e)) = G'.a e
  eb : ∀ e, φ (G.b (Sum.inl e)) = G'.b e
  da : ∀ i, G.a (Sum.inr i) = p
  db : ∀ i, G.b (Sum.inr i) = q

namespace Split
variable {G' : Graph V' E'} (s : Split V G')

/-- Multiplicity with which `H'` uses the edges of `G'` that end at `p` in `G`. -/
def kp (H' : E' → ℕ) : ℕ :=
  ∑ e ∈ univ.filter (fun e => s.G.a (Sum.inl e) = s.p ∨ s.G.b (Sum.inl e) = s.p), H' e

def zero (H' : E' → ℕ) : E' ⊕ Bool → ℕ := Sum.elim H' fun _ => 0

open Classical in
/-- The lift: one digon edge (`i0`) if the `p`-side is met oddly, none if that
already gives a tour, both otherwise. -/
def lift (i0 : Bool) (H' : E' → ℕ) : E' ⊕ Bool → ℕ :=
  Sum.elim H' fun i =>
    if Odd (s.kp H') then (if i = i0 then 1 else 0)
    else if s.G.Tour (zero H') then 0 else 1

theorem not_both (e : E') : ¬ ((s.G.a (Sum.inl e) = s.p ∨ s.G.a (Sum.inl e) = s.q) ∧
    (s.G.b (Sum.inl e) = s.p ∨ s.G.b (Sum.inl e) = s.q)) := by
  rintro ⟨ha, hb⟩
  apply G'.loopless e
  rw [← s.ea, ← s.eb]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
    simp [s.same]

/-- Membership transfers along `φ` for shores that do not separate `p` and `q`. -/
theorem mem_img {S : Finset V} (hS : s.p ∈ S ↔ s.q ∈ S) (x : V) :
    x ∈ S ↔ s.φ x ∈ S.image s.φ := by
  constructor
  · intro hx; exact Finset.mem_image_of_mem _ hx
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    rcases s.fib y x hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h ▸ hy
    · subst h1; subst h2; exact hS.mp hy
    · subst h1; subst h2; exact hS.mpr hy

theorem sum_split (S : Finset V) (H : E' ⊕ Bool → ℕ) :
    ∑ e ∈ s.G.cut S, H e =
      ∑ e ∈ univ.filter (fun e : E' => Sum.inl e ∈ s.G.cut S), H (Sum.inl e) +
      ∑ i ∈ univ.filter (fun i : Bool => Sum.inr i ∈ s.G.cut S), H (Sum.inr i) := by
  simp only [Graph.cut, sum_filter, Fintype.sum_sum_type, mem_filter, mem_univ, true_and]

/-- Non-separating shores: the cut sum equals the contracted cut sum. -/
theorem sum_nonsep {S : Finset V} (hS : s.p ∈ S ↔ s.q ∈ S) (H' : E' → ℕ)
    (H : E' ⊕ Bool → ℕ) (hl : ∀ e, H (Sum.inl e) = H' e) :
    ∑ e ∈ s.G.cut S, H e = ∑ e ∈ G'.cut (S.image s.φ), H' e := by
  rw [s.sum_split]
  have h2 : univ.filter (fun i : Bool => Sum.inr i ∈ s.G.cut S) = ∅ := by
    ext i; simp [Graph.cut, s.da, s.db, hS]
  rw [h2, sum_empty, add_zero]
  apply sum_congr
  · ext e
    simp only [Graph.cut, mem_filter, mem_univ, true_and]
    rw [s.mem_img hS (s.G.a _), s.mem_img hS (s.G.b _), s.ea, s.eb]
  · intro e _; exact hl e

theorem proper_image {S : Finset V} (hS : s.p ∈ S ↔ s.q ∈ S) (h : Proper S) :
    Proper (S.image s.φ) := by
  refine ⟨h.1.image _, fun he => h.2 ?_⟩
  ext x
  simp only [mem_univ, iff_true]
  rw [s.mem_img hS, he]; exact mem_univ _

/-- Parity across the vertex `p`, edge by edge in `ZMod 2`. -/
theorem parity_insert {T : Finset V} (hp : s.p ∉ T) (H : E' ⊕ Bool → ℕ) :
    ((∑ e ∈ s.G.cut (insert s.p T), H e : ℕ) : ZMod 2) =
      (∑ e ∈ s.G.cut T, H e : ℕ) + (∑ e ∈ s.G.starAt s.p, H e : ℕ) := by
  push_cast
  simp only [sum_filter, Graph.starAt, Graph.cut, mem_filter, mem_univ, true_and,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have hl := s.G.loopless e
  simp only [mem_insert, mem_singleton]
  by_cases ha : s.G.a e = s.p <;> by_cases hb : s.G.b e = s.p
  · exact absurd (ha.trans hb.symm) hl
  · simp only [ha, hb, true_or, false_or, true_iff, false_iff, not_not, hp]
    split_ifs <;> simp_all <;> exact (show ∀ x : ZMod 2, 0 = x + x by decide) _
  · simp only [ha, hb, true_or, false_or, iff_true, iff_false, not_not, hp]
    split_ifs <;> simp_all <;> exact (show ∀ x : ZMod 2, 0 = x + x by decide) _
  · simp only [ha, hb, false_or, iff_self, not_true_eq_false, ite_false, add_zero]

theorem star_split (H' : E' → ℕ) (H : E' ⊕ Bool → ℕ) (hl : ∀ e, H (Sum.inl e) = H' e) :
    ∑ e ∈ s.G.starAt s.p, H e = s.kp H' + (H (Sum.inr false) + H (Sum.inr true)) := by
  unfold Graph.starAt
  rw [s.sum_split]
  congr 1
  · unfold kp
    apply sum_congr
    · ext e; have hl := s.G.loopless (Sum.inl e); simp [Graph.cut]; grind
    · intro e _; exact hl e
  · have : univ.filter (fun i : Bool => Sum.inr i ∈ s.G.cut {s.p}) = univ := by
      ext i; simp [Graph.cut, s.da, s.db, s.hpq.symm]
    rw [this]; simp [Fintype.sum_bool]; ring

/-- Core lift: agree off the digon, use it positively, and match the `p`-parity. -/
theorem tour_of {H' : E' → ℕ} (h : G'.Tour H') (H : E' ⊕ Bool → ℕ)
    (hl : ∀ e, H (Sum.inl e) = H' e) (hd : 0 < H (Sum.inr false) + H (Sum.inr true))
    (hpar : Even (s.kp H' + (H (Sum.inr false) + H (Sum.inr true)))) : s.G.Tour H := by
  -- non-separating shores
  have nonsep : ∀ S : Finset V, Proper S → (s.p ∈ S ↔ s.q ∈ S) →
      0 < ∑ e ∈ s.G.cut S, H e ∧ Even (∑ e ∈ s.G.cut S, H e) := by
    intro S hS hpq
    rw [s.sum_nonsep hpq H' H hl]
    exact h _ (s.proper_image hpq hS)
  -- shores with p inside and q outside
  have sep : ∀ S : Finset V, s.p ∈ S → s.q ∉ S →
      0 < ∑ e ∈ s.G.cut S, H e ∧ Even (∑ e ∈ s.G.cut S, H e) := by
    intro S hp hq
    constructor
    · rw [s.sum_split]
      have hall : univ.filter (fun i : Bool => Sum.inr i ∈ s.G.cut S) = univ := by
        ext i; simp [Graph.cut, s.da, s.db, hp, hq]
      rw [hall, Fintype.sum_bool]
      omega
    · set T := S.erase s.p
      have hT : S = insert s.p T := (insert_erase hp).symm
      have hpT : s.p ∉ T := notMem_erase _ _
      have hqT : s.q ∉ T := fun h => hq (mem_of_mem_erase h)
      have hTe : Even (∑ e ∈ s.G.cut T, H e) := by
        by_cases hne : T.Nonempty
        · exact (nonsep T ⟨hne, fun hu => hpT (hu ▸ mem_univ _)⟩
            (by simp [hpT, hqT])).2
        · rw [not_nonempty_iff_eq_empty.mp hne]
          simp [Graph.cut]
      rw [← ZMod.natCast_eq_zero_iff_even] at hTe hpar ⊢
      rw [hT, s.parity_insert hpT, hTe, s.star_split H' H hl]
      simpa using hpar
  intro S hS
  by_cases hp : s.p ∈ S <;> by_cases hq : s.q ∈ S
  · exact nonsep S hS (by simp [hp, hq])
  · exact sep S hp hq
  · have := sep Sᶜ (by simp [hp]) (by simp [hq])
    rwa [s.G.cut_compl] at this
  · exact nonsep S hS (by simp [hp, hq])

theorem lift_tour {H' : E' → ℕ} (h : G'.Tour H') (i0 : Bool) : s.G.Tour (s.lift i0 H') := by
  by_cases hk : Odd (s.kp H')
  · apply s.tour_of h _ (fun _ => rfl)
    · cases i0 <;> simp [lift, hk]
    · cases i0 <;> simp [lift, hk]
  · by_cases ht : s.G.Tour (zero H')
    · have ht' : s.G.Tour (Sum.elim H' fun _ => 0) := ht
      have : s.lift i0 H' = zero H' := by
        funext e; cases e <;> simp [lift, zero, hk, ht']
      rw [this]; exact ht
    · apply s.tour_of h _ (fun _ => rfl)
      · simp [lift, hk, ht]
      · simp only [lift, Sum.elim_inr, hk, ht, ite_false]
        exact (Nat.not_odd_iff_even.mp hk).add (by decide)

theorem lift_le (i0 : Bool) (H' : E' → ℕ) (i : Bool) :
    (s.lift i0 H' (Sum.inr i) : ℝ) ≤ if Odd (s.kp H') then (if i = i0 then 1 else 0) else 1 := by
  simp only [lift, Sum.elim_inr]
  split_ifs <;> norm_num

/-- Uniform choice of the digon edge used on odd lifts. -/
def coin {α : Type} (L : Law α) : Law (α × Bool) where
  support := L.support ×ˢ univ
  w z := L.w z.1 / 2
  nn z := div_nonneg (L.nn _) (by norm_num)
  total := by
    rw [sum_product]; simp [Fintype.sum_bool, ← L.total]
    exact sum_congr rfl fun _ _ => by ring

theorem coin_avg {α : Type} (L : Law α) (f : α → Bool → ℝ) :
    (coin L).avg (fun z => f z.1 z.2) = L.avg (fun a => (f a false + f a true) / 2) := by
  simp only [Law.avg, coin, sum_product, Fintype.sum_bool]
  exact sum_congr rfl fun _ _ => by ring

/-- **Digon lift.** A law of tours of the contracted graph with loads at most `2/3`
that meets the `p`-side oddly with probability at least `2/3` lifts to a law of
tours of `G` with loads at most `2/3`. -/
theorem lift_law {α : Type} (L : Law α) (τ : α → E' → ℕ) (hv : ∀ a, G'.Tour (τ a))
    (hload : ∀ e, L.avg (fun a => (τ a e : ℝ)) ≤ 2/3)
    (hodd : 2/3 ≤ L.avg (fun a => if Odd (s.kp (τ a)) then 1 else 0)) :
    (∀ z : α × Bool, s.G.Tour (s.lift z.2 (τ z.1))) ∧
    ∀ e, (coin L).avg (fun z => (s.lift z.2 (τ z.1) e : ℝ)) ≤ 2/3 := by
  refine ⟨fun z => s.lift_tour (hv z.1) z.2, ?_⟩
  rintro (e | i)
  · rw [coin_avg (f := fun a b => (s.lift b (τ a) (Sum.inl e) : ℝ))]
    simpa [lift] using hload e
  · rw [coin_avg (f := fun a b => (s.lift b (τ a) (Sum.inr i) : ℝ))]
    have hb : ∀ a, ((s.lift false (τ a) (Sum.inr i) : ℝ) + s.lift true (τ a) (Sum.inr i)) / 2
        ≤ 1 - (if Odd (s.kp (τ a)) then 1 else 0) / 2 := by
      intro a
      by_cases hk : Odd (s.kp (τ a))
      · have h3 : (s.lift false (τ a) (Sum.inr i) : ℝ) + s.lift true (τ a) (Sum.inr i) = 1 := by
          cases i <;> simp [lift, hk]
        simp only [hk, ↓reduceIte, h3]; norm_num
      · have h1 := s.lift_le false (τ a) i
        have h2 := s.lift_le true (τ a) i
        simp only [hk, ↓reduceIte] at h1 h2 ⊢; linarith
    calc _ ≤ L.avg (fun a => 1 - (if Odd (s.kp (τ a)) then 1 else 0) / 2) := L.mono hb
      _ = 1 - L.avg (fun a => if Odd (s.kp (τ a)) then 1 else 0) / 2 := by
          rw [Law.sub, Law.const]
          have := L.mul (1/2) (fun a => if Odd (s.kp (τ a)) then (1:ℝ) else 0)
          simp only [one_div] at this ⊢
          rw [show (fun a => (if Odd (s.kp (τ a)) then (1:ℝ) else 0) / 2) =
              (fun a => 2⁻¹ * (if Odd (s.kp (τ a)) then (1:ℝ) else 0)) from
              funext fun _ => by ring, this]; ring
      _ ≤ 2/3 := by linarith

end Split

/-- Any law of tours with all loads at most `2/3` gives the all-cost `4/3` bound. -/
theorem law_bound {V E α : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (L : Law α) (τ : α → E → ℕ) (hv : ∀ a, G.Tour (τ a))
    (hload : ∀ e, L.avg (fun a => (τ a e : ℝ)) ≤ 2/3) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H : E → ℕ, G.Tour H ∧ cost c (fun e => (H e : ℝ)) ≤ 4/3 * cost c half := by
  obtain ⟨a, ha⟩ := L.some_le (fun a => cost c (fun e => (τ a e : ℝ)))
  refine ⟨τ a, hv a, ha.trans ?_⟩
  rw [avg_cost]
  exact gap hc _ fun e => by linarith [hload e]

/-- **Digon lift, cost form.** -/
theorem Split.fourThirds {G' : Graph V' E'} (s : Split V G') {α : Type} (L : Law α)
    (τ : α → E' → ℕ) (hv : ∀ a, G'.Tour (τ a))
    (hload : ∀ e, L.avg (fun a => (τ a e : ℝ)) ≤ 2/3)
    (hodd : 2/3 ≤ L.avg (fun a => if Odd (s.kp (τ a)) then 1 else 0))
    (c : E' ⊕ Bool → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ H, s.G.Tour H ∧ cost c (fun e => (H e : ℝ)) ≤ 4/3 * cost c half := by
  obtain ⟨h1, h2⟩ := s.lift_law L τ hv hload hodd
  exact law_bound s.G (Split.coin L) (fun z => s.lift z.2 (τ z.1)) h1 h2 c hc

/-- **Hamiltonian decompositions have gap one.** Two simple tours that partition
the edges give a tour of cost at most the half vector, for all costs `c ≥ 0`. -/
theorem hamDecomp_gap {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (H₁ H₂ : E → ℕ) (h₁ : G.Tour H₁) (h₂ : G.Tour H₂)
    (hp : ∀ e, H₁ e + H₂ e = 1) (c : E → ℝ) :
    ∃ H : E → ℕ, G.Tour H ∧ cost c (fun e => (H e : ℝ)) ≤ cost c half := by
  have hs : cost c (fun e => (H₁ e : ℝ)) + cost c (fun e => (H₂ e : ℝ)) =
      2 * cost c half := by
    unfold cost half
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have : (H₁ e : ℝ) + H₂ e = 1 := by exact_mod_cast hp e
    linear_combination c e * this
  by_cases h : cost c (fun e => (H₁ e : ℝ)) ≤ cost c half
  · exact ⟨H₁, h₁, h⟩
  · exact ⟨H₂, h₂, by linarith⟩

end TSP.UnitLift
