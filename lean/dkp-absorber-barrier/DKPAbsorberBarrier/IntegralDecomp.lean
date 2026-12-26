module

public import DKPAbsorberBarrier.Basic
public import Mathlib.Tactic

/-!
# Graver–Jurkat / Wilson Integral `K_q`-Decomposition Theorem for Graphs (`r = 2`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Gives a self-contained elementary proof (with no external matrix normal-form machinery) that for
every integer `q ≥ 3` and every `K_q`-divisible simple graph `E_L` on a vertex set `V_L` of size
`|V_L| ≥ q + 2`, there exists an integral `K_q`-decomposition `w : Finset V → ℤ` supported on
`V_L.powersetCard q` satisfying
`∑ Q ∈ V_L.powersetCard q, (if e ∈ cliqueEdges Q then w Q else 0) = if e ∈ E_L then 1 else 0`
for every `e ∈ V_L.powersetCard 2`.
-/

@[expose] public section

namespace DKPAbsorberBarrier.IntegralDecomp

open Finset

section IntegralSpan

/-- Edge pairs of `Fin n`. -/
def pairsFin (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 2

/-- `q`-cliques of `Fin n`. -/
def cliquesFin (q n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard q

/-- Indicator of a single pair `e₀`. -/
def edgeInd {n : ℕ} (e₀ e : Finset (Fin n)) : ℤ :=
  if e = e₀ then 1 else 0

/-- Indicator of edges of a clique `Q`. -/
def cliqueInd {n : ℕ} (Q e : Finset (Fin n)) : ℤ :=
  if e ∈ cliqueEdges Q then 1 else 0

/-- Membership in the `ℤ`-span of `q`-clique edge indicators on `Fin n`. -/
def InSpan (q n : ℕ) (f : Finset (Fin n) → ℤ) : Prop :=
  ∃ w : Finset (Fin n) → ℤ, ∀ e ∈ pairsFin n,
    (∑ Q ∈ cliquesFin q n, w Q * cliqueInd Q e) = f e

/-- `K_q`-divisibility for a `ℤ`-weighted graph `f` on `Fin n`. -/
def IsDivisible (q n : ℕ) (f : Finset (Fin n) → ℤ) : Prop :=
  (∀ v : Fin n, ((q - 1 : ℕ) : ℤ) ∣ ∑ e ∈ pairsFin n, if v ∈ e then f e else 0) ∧
  ((q.choose 2 : ℕ) : ℤ) ∣ ∑ e ∈ pairsFin n, f e

lemma mem_pairsFin_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ pairsFin n ↔ e.card = 2 := by
  simp [pairsFin, Finset.mem_powersetCard]

lemma mem_cliquesFin_iff {q n : ℕ} {Q : Finset (Fin n)} :
    Q ∈ cliquesFin q n ↔ Q.card = q := by
  simp [cliquesFin, Finset.mem_powersetCard]

lemma inSpan_zero (q n : ℕ) : InSpan q n (fun _ => 0) :=
  ⟨fun _ => 0, fun _ _ => by simp⟩

lemma inSpan_add {q n : ℕ} {f g : Finset (Fin n) → ℤ} (hf : InSpan q n f) (hg : InSpan q n g) :
    InSpan q n (fun e => f e + g e) := by
  rcases hf with ⟨w₁, hw₁⟩
  rcases hg with ⟨w₂, hw₂⟩
  refine ⟨fun Q => w₁ Q + w₂ Q, fun e he => ?_⟩
  simp only [add_mul, Finset.sum_add_distrib, hw₁ e he, hw₂ e he]

lemma inSpan_neg {q n : ℕ} {f : Finset (Fin n) → ℤ} (hf : InSpan q n f) :
    InSpan q n (fun e => -f e) := by
  rcases hf with ⟨w, hw⟩
  refine ⟨fun Q => -w Q, fun e he => ?_⟩
  simp only [neg_mul, Finset.sum_neg_distrib, hw e he]

lemma inSpan_sub {q n : ℕ} {f g : Finset (Fin n) → ℤ} (hf : InSpan q n f) (hg : InSpan q n g) :
    InSpan q n (fun e => f e - g e) := by
  have := inSpan_add hf (inSpan_neg hg)
  simpa [sub_eq_add_neg] using this

lemma inSpan_smul {q n : ℕ} (c : ℤ) {f : Finset (Fin n) → ℤ} (hf : InSpan q n f) :
    InSpan q n (fun e => c * f e) := by
  rcases hf with ⟨w, hw⟩
  refine ⟨fun Q => c * w Q, fun e he => ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, hw e he]

lemma inSpan_congr {q n : ℕ} {f g : Finset (Fin n) → ℤ}
    (h : ∀ e ∈ pairsFin n, f e = g e) (hf : InSpan q n f) : InSpan q n g := by
  rcases hf with ⟨w, hw⟩
  exact ⟨w, fun e he => (hw e he).trans (h e he)⟩

lemma inSpan_cliqueInd {q n : ℕ} {Q₀ : Finset (Fin n)} (hQ₀ : Q₀.card = q) :
    InSpan q n (cliqueInd Q₀) := by
  refine ⟨fun Q => if Q = Q₀ then 1 else 0, fun e _ => ?_⟩
  rw [Finset.sum_eq_single Q₀]
  · simp
  · intro Q _ hne; simp [hne]
  · intro h; exact absurd (mem_cliquesFin_iff.mpr hQ₀) h

lemma inSpan_finset_sum {q n : ℕ} {α : Type*} (s : Finset α) (F : α → Finset (Fin n) → ℤ)
    (hF : ∀ a ∈ s, InSpan q n (F a)) :
    InSpan q n (fun e => ∑ a ∈ s, F a e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSpan_zero q n
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    refine inSpan_congr (fun e _ => ?_) (inSpan_add h1 h2)
    rw [Finset.sum_insert ha]

lemma isDivisible_cliqueInd {q n : ℕ} {Q : Finset (Fin n)} (hQ : Q.card = q) :
    IsDivisible q n (cliqueInd Q) := by
  constructor
  · intro v
    have hsum : (∑ e ∈ pairsFin n, if v ∈ e then cliqueInd Q e else 0) =
        (((cliqueEdges Q).filter (fun e => v ∈ e)).card : ℤ) := by
      have hsub : (cliqueEdges Q).filter (fun e => v ∈ e) ⊆ pairsFin n := fun e he =>
        mem_pairsFin_iff.mpr (mem_cliqueEdges_iff.mp (Finset.mem_filter.mp he).1).2
      rw [← Finset.sum_subset hsub]
      · trans ∑ _e ∈ (cliqueEdges Q).filter (fun e => v ∈ e), (1 : ℤ)
        · refine Finset.sum_congr rfl fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨heQ, hve⟩
          simp [cliqueInd, heQ, hve]
        · simp
      · intro e _ hnot
        simp only [Finset.mem_filter, not_and] at hnot
        by_cases hve : v ∈ e
        · have heQ : e ∉ cliqueEdges Q := fun h => hnot h hve
          simp [cliqueInd, hve, heQ]
        · simp [hve]
    rw [hsum]
    by_cases hv : v ∈ Q
    · rw [cliqueEdges_filter_mem_card hv, hQ]
    · have hempty : (cliqueEdges Q).filter (fun e => v ∈ e) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro heQ hve
        exact hv ((mem_cliqueEdges_iff.mp heQ).1 hve)
      rw [hempty]; simp
  · have hsum : (∑ e ∈ pairsFin n, cliqueInd Q e) = ((cliqueEdges Q).card : ℤ) := by
      have hsub : cliqueEdges Q ⊆ pairsFin n := fun e he =>
        mem_pairsFin_iff.mpr (mem_cliqueEdges_iff.mp he).2
      rw [← Finset.sum_subset hsub]
      · trans ∑ _e ∈ cliqueEdges Q, (1 : ℤ)
        · refine Finset.sum_congr rfl fun e he => by simp [cliqueInd, he]
        · simp
      · intro e _ hnot; simp [cliqueInd, hnot]
    rw [hsum, card_cliqueEdges, hQ]

lemma isDivisible_sub {q n : ℕ} {f g : Finset (Fin n) → ℤ}
    (hf : IsDivisible q n f) (hg : IsDivisible q n g) :
    IsDivisible q n (fun e => f e - g e) := by
  constructor
  · intro v
    have h : (∑ e ∈ pairsFin n, if v ∈ e then f e - g e else 0) =
        (∑ e ∈ pairsFin n, if v ∈ e then f e else 0) -
        (∑ e ∈ pairsFin n, if v ∈ e then g e else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [h]
    exact dvd_sub (hf.1 v) (hg.1 v)
  · rw [Finset.sum_sub_distrib]
    exact dvd_sub hf.2 hg.2

lemma isDivisible_of_inSpan {q n : ℕ} {f : Finset (Fin n) → ℤ} (hf : InSpan q n f) :
    IsDivisible q n f := by
  rcases hf with ⟨w, hw⟩
  constructor
  · intro v
    have h1 : (∑ e ∈ pairsFin n, if v ∈ e then f e else 0) =
        ∑ Q ∈ cliquesFin q n, w Q * (∑ e ∈ pairsFin n, if v ∈ e then cliqueInd Q e else 0) := by
      trans ∑ e ∈ pairsFin n, ∑ Q ∈ cliquesFin q n,
          w Q * (if v ∈ e then cliqueInd Q e else 0)
      · refine Finset.sum_congr rfl fun e he => ?_
        rw [← hw e he]
        by_cases hve : v ∈ e <;> simp [hve]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q _ => by rw [Finset.mul_sum]
    rw [h1]
    exact Finset.dvd_sum fun Q hQ =>
      dvd_mul_of_dvd_right ((isDivisible_cliqueInd (mem_cliquesFin_iff.mp hQ)).1 v) _
  · have h2 : (∑ e ∈ pairsFin n, f e) =
        ∑ Q ∈ cliquesFin q n, w Q * (∑ e ∈ pairsFin n, cliqueInd Q e) := by
      trans ∑ e ∈ pairsFin n, ∑ Q ∈ cliquesFin q n, w Q * cliqueInd Q e
      · exact Finset.sum_congr rfl fun e he => (hw e he).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q _ => by rw [Finset.mul_sum]
    rw [h2]
    exact Finset.dvd_sum fun Q hQ =>
      dvd_mul_of_dvd_right (isDivisible_cliqueInd (mem_cliquesFin_iff.mp hQ)).2 _

private lemma pair_ne_of_not_mem {α : Type*} [DecidableEq α] {u v x y : α}
    (h : u ∉ ({x, y} : Finset α)) : ({u, v} : Finset α) ≠ {x, y} :=
  fun heq => h (heq ▸ by simp)

/-- Alternating `4`-cycle generator `ind {a,c} + ind {b,d} - ind {a,d} - ind {b,c}` lies in
`InSpan q n` whenever `n ≥ q + 2` and `a, b, c, d` are pairwise distinct. -/
lemma four_cycle_inSpan {q n : ℕ} (hq : 3 ≤ q) (hn : q + 2 ≤ n)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    InSpan q n (fun e => edgeInd {a, c} e + edgeInd {b, d} e - edgeInd {a, d} e - edgeInd {b, c} e) := by
  let X : Finset (Fin n) := {a, b, c, d}
  have hXcard : X.card = 4 := by
    simp [X, hab, hac, had, hbc, hbd, hcd]
  have hrem_card : q - 2 ≤ (Finset.univ \ X).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin, hXcard]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrem_card
  have hnotS : ∀ x ∈ X, x ∉ S := fun x hx hxS => (Finset.mem_sdiff.mp (hSsub hxS)).2 hx
  have haS : a ∉ S := hnotS a (by simp [X])
  have hbS : b ∉ S := hnotS b (by simp [X])
  have hcS : c ∉ S := hnotS c (by simp [X])
  have hdS : d ∉ S := hnotS d (by simp [X])
  let Qac := insert a (insert c S)
  let Qbd := insert b (insert d S)
  let Qad := insert a (insert d S)
  let Qbc := insert b (insert c S)
  have hcard_ins : ∀ x y : Fin n, x ≠ y → x ∉ S → y ∉ S → (insert x (insert y S)).card = q := by
    intro x y hxy hx hy
    rw [Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy, hScard]
    omega
  have hcomb := inSpan_sub (inSpan_sub (inSpan_add
    (inSpan_cliqueInd (hcard_ins a c hac haS hcS))
    (inSpan_cliqueInd (hcard_ins b d hbd hbS hdS)))
    (inSpan_cliqueInd (hcard_ins a d had haS hdS)))
    (inSpan_cliqueInd (hcard_ins b c hbc hbS hcS))
  refine inSpan_congr (fun e he => ?_) hcomb
  obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
  -- Express membership in `cliqueEdges (insert x (insert y S))` via indicator of `{u, v} ⊆ S ∪ {x, y}`:
  -- For any `z`: `ind_Qac - ind_Qad = 0` whenever `u, v ∈ S` or `u ∈ S, v ∉ X` etc.
  -- Clean factorized identity: `1_{u,v ∈ A} = 1_{u ∈ A} * 1_{v ∈ A}`!
  let iS (z : Fin n) : ℤ := if z ∈ S then 1 else 0
  let ia (z : Fin n) : ℤ := if z = a then 1 else 0
  let ib (z : Fin n) : ℤ := if z = b then 1 else 0
  let ic (z : Fin n) : ℤ := if z = c then 1 else 0
  let id' (z : Fin n) : ℤ := if z = d then 1 else 0
  have hQ_eq : ∀ (x y : Fin n) (ix iy : Fin n → ℤ),
      (∀ z, ix z = if z = x then 1 else 0) → (∀ z, iy z = if z = y then 1 else 0) →
      x ≠ y → x ∉ S → y ∉ S →
      cliqueInd (insert x (insert y S)) {u, v} =
        (iS u + ix u + iy u) * (iS v + ix v + iy v) := by
    intro x y ix iy hix hiy hxy hxS hyS
    have hmem : ∀ z, (if z ∈ insert x (insert y S) then (1 : ℤ) else 0) = iS z + ix z + iy z := by
      intro z
      rw [hix z, hiy z]
      by_cases hzx : z = x
      · subst hzx; simp [iS, hxy, hxS]
      · by_cases hzy : z = y
        · subst hzy; simp [iS, hzx, hyS]
        · by_cases hzS : z ∈ S <;> simp [iS, hzx, hzy, hzS]
    rw [← hmem u, ← hmem v]
    simp only [cliqueInd, pair_mem_cliqueEdges_iff]
    by_cases hu : u ∈ insert x (insert y S) <;> by_cases hv : v ∈ insert x (insert y S) <;> simp [hu, hv, huv]
  have hE_eq : ∀ (x y : Fin n) (ix iy : Fin n → ℤ),
      (∀ z, ix z = if z = x then 1 else 0) → (∀ z, iy z = if z = y then 1 else 0) →
      x ≠ y →
      edgeInd {x, y} {u, v} = ix u * iy v + iy u * ix v := by
    intro x y ix iy hix hiy hxy
    rw [hix u, hix v, hiy u, hiy v]
    by_cases hux : u = x
    · subst hux
      by_cases hvy : v = y
      · subst hvy; simp [edgeInd, hxy]
      · have hne : ({u, v} : Finset (Fin n)) ≠ {u, y} := fun h => by
          have : v ∈ ({u, y} : Finset (Fin n)) := h ▸ by simp
          simp [huv.symm, hvy] at this
        simp [edgeInd, hxy, hvy, hne]
    · by_cases huy : u = y
      · subst huy
        by_cases hvx : v = x
        · subst hvx; simp [edgeInd, hxy.symm, Finset.pair_comm]
        · have hne : ({u, v} : Finset (Fin n)) ≠ {x, u} := fun h => by
            have : v ∈ ({x, u} : Finset (Fin n)) := h ▸ by simp
            simp [hvx, huv.symm] at this
          simp [edgeInd, hux, hvx, hne]
      · have hne : ({u, v} : Finset (Fin n)) ≠ {x, y} :=
          pair_ne_of_not_mem (by simp [hux, huy])
        simp [edgeInd, hux, huy, hne]
  rw [hQ_eq a c ia ic (fun _ => rfl) (fun _ => rfl) hac haS hcS,
      hQ_eq b d ib id' (fun _ => rfl) (fun _ => rfl) hbd hbS hdS,
      hQ_eq a d ia id' (fun _ => rfl) (fun _ => rfl) had haS hdS,
      hQ_eq b c ib ic (fun _ => rfl) (fun _ => rfl) hbc hbS hcS,
      hE_eq a c ia ic (fun _ => rfl) (fun _ => rfl) hac,
      hE_eq b d ib id' (fun _ => rfl) (fun _ => rfl) hbd,
      hE_eq a d ia id' (fun _ => rfl) (fun _ => rfl) had,
      hE_eq b c ib ic (fun _ => rfl) (fun _ => rfl) hbc]
  ring

/-- Helper gadget for `g(x, y, R)`: `∑ r ∈ R, cliqueInd (U \ {r}) - (q-2)(cliqueInd (U \ {x}) + cliqueInd (U \ {y}))`. -/
private lemma star_edge_gadget_inSpan {q n : ℕ} (hq : 3 ≤ q)
    {R : Finset (Fin n)} (hR : R.card = q - 1) {x y : Fin n} (hxy : x ≠ y) (hxR : x ∉ R) (hyR : y ∉ R) :
    InSpan q n (fun e => ((q - 1 : ℕ) : ℤ) * edgeInd {x, y} e - ((q - 1 : ℕ) : ℤ) * cliqueInd R e) := by
  let U := insert x (insert y R)
  have hUcard : U.card = q + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxR]), Finset.card_insert_of_notMem hyR, hR]
    omega
  have h1 : InSpan q n (fun e => ∑ r ∈ R, cliqueInd (U.erase r) e) := by
    refine inSpan_finset_sum R (fun r => cliqueInd (U.erase r)) fun r hr => ?_
    refine inSpan_cliqueInd ?_
    have hrU : r ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)
    rw [Finset.card_erase_of_mem hrU, hUcard]; omega
  have h2 : InSpan q n (cliqueInd (U.erase x)) := by
    refine inSpan_cliqueInd ?_
    rw [Finset.card_erase_of_mem (Finset.mem_insert_self x _), hUcard]; omega
  have h3 : InSpan q n (cliqueInd (U.erase y)) := by
    refine inSpan_cliqueInd ?_
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)), hUcard]; omega
  have hcomb := inSpan_sub (inSpan_sub h1 (inSpan_smul ((q - 2 : ℕ) : ℤ) h2))
    (inSpan_smul ((q - 2 : ℕ) : ℤ) h3)
  refine inSpan_congr (fun e he => ?_) hcomb
  obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
  -- Express every term via indicators `ix, iy, iR`!
  let ix (z : Fin n) : ℤ := if z = x then 1 else 0
  let iy (z : Fin n) : ℤ := if z = y then 1 else 0
  let iR (z : Fin n) : ℤ := if z ∈ R then 1 else 0
  have hsum_er : (∑ r ∈ R, cliqueInd (U.erase r) {u, v}) =
      (if u ∈ U ∧ v ∈ U then ((q - 1 : ℕ) : ℤ) - iR u - iR v else 0) := by
    by_cases hUV : u ∈ U ∧ v ∈ U
    · simp only [hUV.1, hUV.2, and_self, ↓reduceIte]
      have hterm : ∀ r ∈ R, cliqueInd (U.erase r) {u, v} =
          1 - (if r = u then 1 else 0) - (if r = v then 1 else 0) := by
        intro r _
        simp only [cliqueInd, pair_mem_cliqueEdges_iff, Finset.mem_erase]
        by_cases hru : r = u
        · subst hru; simp [huv]
        · by_cases hrv : r = v
          · subst hrv; simp [hru]
          · simp [hUV.1, hUV.2, huv, hru, hrv, Ne.symm hru, Ne.symm hrv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hc1 : (∑ _r ∈ R, (1 : ℤ)) = ((q - 1 : ℕ) : ℤ) := by simp [hR]
      have hcu : (∑ r ∈ R, if r = u then (1 : ℤ) else 0) = iR u := by simp [iR]
      have hcv : (∑ r ∈ R, if r = v then (1 : ℤ) else 0) = iR v := by simp [iR]
      rw [hc1, hcu, hcv]
    · simp only [hUV, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [cliqueInd, pair_mem_cliqueEdges_iff, Finset.mem_erase, ite_eq_right_iff]
      intro h
      exact absurd ⟨h.1.2, h.2.1.2⟩ hUV
  have hmemU : ∀ z, (if z ∈ U then (1 : ℤ) else 0) = ix z + iy z + iR z := by
    intro z
    by_cases hzx : z = x
    · subst hzx; simp [U, ix, iy, iR, hxy, hxR]
    · by_cases hzy : z = y
      · subst hzy; simp [U, ix, iy, iR, hzx, hyR]
      · by_cases hzR : z ∈ R <;> simp [U, ix, iy, iR, hzx, hzy, hzR]
  have hUx : cliqueInd (U.erase x) {u, v} = (iy u + iR u) * (iy v + iR v) := by
    have hm : ∀ z, (if z ∈ U.erase x then (1 : ℤ) else 0) = iy z + iR z := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp [iy, iR, hxy, hxR]
      · by_cases hzy : z = y
        · subst hzy; simp [U, iy, iR, hzx, hyR]
        · by_cases hzR : z ∈ R <;> simp [U, iy, iR, hzx, hzy, hzR]
    rw [← hm u, ← hm v]
    simp only [cliqueInd, pair_mem_cliqueEdges_iff]
    by_cases hu : u ∈ U.erase x <;> by_cases hv : v ∈ U.erase x <;> simp [hu, hv, huv]
  have hUy : cliqueInd (U.erase y) {u, v} = (ix u + iR u) * (ix v + iR v) := by
    have hm : ∀ z, (if z ∈ U.erase y then (1 : ℤ) else 0) = ix z + iR z := by
      intro z
      by_cases hzy : z = y
      · subst hzy; simp [ix, iR, hxy.symm, hyR]
      · by_cases hzx : z = x
        · subst hzx; simp [U, ix, iR, hzy, hxR]
        · by_cases hzR : z ∈ R <;> simp [U, ix, iR, hzx, hzy, hzR]
    rw [← hm u, ← hm v]
    simp only [cliqueInd, pair_mem_cliqueEdges_iff]
    by_cases hu : u ∈ U.erase y <;> by_cases hv : v ∈ U.erase y <;> simp [hu, hv, huv]
  have hR_ind : cliqueInd R {u, v} = iR u * iR v := by
    simp only [cliqueInd, pair_mem_cliqueEdges_iff, iR]
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp [hu, hv, huv]
  have hE_ind : edgeInd {x, y} {u, v} = ix u * iy v + iy u * ix v := by
    dsimp only [ix, iy]
    by_cases hux : u = x
    · subst hux
      by_cases hvy : v = y
      · subst hvy; simp [edgeInd, hxy]
      · have hne : ({u, v} : Finset (Fin n)) ≠ {u, y} := fun h => by
          have : v ∈ ({u, y} : Finset (Fin n)) := h ▸ by simp
          simp [huv.symm, hvy] at this
        simp [edgeInd, hxy, hvy, hne]
    · by_cases huy : u = y
      · subst huy
        by_cases hvx : v = x
        · subst hvx; simp [edgeInd, hxy.symm, Finset.pair_comm]
        · have hne : ({u, v} : Finset (Fin n)) ≠ {x, u} := fun h => by
            have : v ∈ ({x, u} : Finset (Fin n)) := h ▸ by simp
            simp [hvx, huv.symm] at this
          simp [edgeInd, hux, hvx, hne]
      · have hne : ({u, v} : Finset (Fin n)) ≠ {x, y} :=
          pair_ne_of_not_mem (by simp [hux, huy])
        simp [edgeInd, hux, huy, hne]
  have hsum_er' : (∑ r ∈ R, cliqueInd (U.erase r) {u, v}) =
      (ix u + iy u + iR u) * (ix v + iy v + iR v) * (((q - 1 : ℕ) : ℤ) - iR u - iR v) := by
    rw [hsum_er, ← hmemU u, ← hmemU v]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]
  have hq2 : ((q - 2 : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) - 1 := by omega
  have hix_uv : ix u * ix v = 0 := by
    by_cases h1 : u = x <;> by_cases h2 : v = x
    · exact absurd (h1.trans h2.symm) huv
    · simp [ix, h1, h2]
    · simp [ix, h1, h2]
    · simp [ix, h1, h2]
  have hiy_uv : iy u * iy v = 0 := by
    by_cases h1 : u = y <;> by_cases h2 : v = y
    · exact absurd (h1.trans h2.symm) huv
    · simp [iy, h1, h2]
    · simp [iy, h1, h2]
    · simp [iy, h1, h2]
  have hcases : ∀ z, (ix z = 1 ∧ iy z = 0 ∧ iR z = 0) ∨ (ix z = 0 ∧ iy z = 1 ∧ iR z = 0) ∨
      (ix z = 0 ∧ iy z = 0 ∧ iR z = 1) ∨ (ix z = 0 ∧ iy z = 0 ∧ iR z = 0) := by
    intro z
    by_cases hzx : z = x
    · subst hzx; exact Or.inl ⟨by simp [ix], by simp [iy, hxy], by simp [iR, hxR]⟩
    · by_cases hzy : z = y
      · subst hzy; exact Or.inr (Or.inl ⟨by simp [ix, hzx], by simp [iy], by simp [iR, hyR]⟩)
      · by_cases hzR : z ∈ R
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [ix, hzx], by simp [iy, hzy], by simp [iR, hzR]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by simp [ix, hzx], by simp [iy, hzy], by simp [iR, hzR]⟩))
  rw [hsum_er', hUx, hUy, hR_ind, hE_ind, hq2]
  rcases hcases u with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases hcases v with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
  simp only [h1, h2, h3, g1, g2, g3] at hix_uv hiy_uv ⊢ <;>
  first | (exfalso; norm_num at hix_uv; done) | (exfalso; norm_num at hiy_uv; done) | ring

/-- For any three distinct vertices `a, b, c`, `(q - 1) * (ind {a, b} - ind {a, c}) ∈ InSpan q n`. -/
lemma adj_edge_diff_mul_inSpan {q n : ℕ} (hq : 3 ≤ q) (hn : q + 2 ≤ n)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    InSpan q n (fun e => ((q - 1 : ℕ) : ℤ) * (edgeInd {a, b} e - edgeInd {a, c} e)) := by
  let X : Finset (Fin n) := {a, b, c}
  have hXcard : X.card = 3 := by simp [X, hab, hac, hbc]
  have hrem_card : q - 1 ≤ (Finset.univ \ X).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin, hXcard]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem_card
  have haR : a ∉ R := fun h => (Finset.mem_sdiff.mp (hRsub h)).2 (by simp [X])
  have hbR : b ∉ R := fun h => (Finset.mem_sdiff.mp (hRsub h)).2 (by simp [X])
  have hcR : c ∉ R := fun h => (Finset.mem_sdiff.mp (hRsub h)).2 (by simp [X])
  have h1 := star_edge_gadget_inSpan hq hRcard hab haR hbR
  have h2 := star_edge_gadget_inSpan hq hRcard hac haR hcR
  refine inSpan_congr (fun e _ => ?_) (inSpan_sub h1 h2)
  ring

/-- For ANY two edges `e₁, e₂ ∈ pairsFin n`, `(q - 1) * (ind e₁ - ind e₂) ∈ InSpan q n`. -/
lemma any_edge_diff_mul_inSpan {q n : ℕ} (hq : 3 ≤ q) (hn : q + 2 ≤ n)
    {e₁ e₂ : Finset (Fin n)} (he₁ : e₁ ∈ pairsFin n) (he₂ : e₂ ∈ pairsFin n) :
    InSpan q n (fun e => ((q - 1 : ℕ) : ℤ) * (edgeInd e₁ e - edgeInd e₂ e)) := by
  by_cases heq : e₁ = e₂
  · subst heq
    refine inSpan_congr (fun e _ => by ring) (inSpan_zero q n)
  · obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he₁)
    obtain ⟨c, d, hcd, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he₂)
    by_cases hac : a = c
    · subst hac
      have hbd : b ≠ d := fun h => heq (by rw [h])
      exact adj_edge_diff_mul_inSpan hq hn hab hcd hbd
    · by_cases had : a = d
      · subst had
        have hbc : b ≠ c := fun h => heq (by rw [h, Finset.pair_comm])
        simpa [Finset.pair_comm c a] using adj_edge_diff_mul_inSpan hq hn hab hcd.symm hbc
      · by_cases hbc : b = c
        · subst hbc
          have h := adj_edge_diff_mul_inSpan hq hn hab.symm hcd had
          simpa [Finset.pair_comm b a] using h
        · by_cases hbd : b = d
          · subst hbd
            have h := adj_edge_diff_mul_inSpan hq hn hab.symm hcd.symm hac
            simpa [Finset.pair_comm b a, Finset.pair_comm b c] using h
          · have h1 := adj_edge_diff_mul_inSpan hq hn hab hac hbc
            have h2 := adj_edge_diff_mul_inSpan hq hn (Ne.symm hac) hcd had
            refine inSpan_congr (fun e _ => ?_) (inSpan_add h1 (by simpa [Finset.pair_comm c a] using h2))
            ring

/-- Reduction lemma: for any `IsDivisible q n f` (`q ≥ 3, n ≥ q + 2`), there exist integers `A, B, C`
with `A + B + C = ∑ e ∈ pairsFin n, f e` such that
`f - (A * ind {0,1} + B * ind {0,2} + C * ind {1,2}) ∈ InSpan q n`. -/
lemma reduce_to_triangle {q n : ℕ} (hq : 3 ≤ q) (hn : q + 2 ≤ n)
    (f : Finset (Fin n) → ℤ) (hf : IsDivisible q n f) :
    ∃ A B C : ℤ,
      let v0 : Fin n := ⟨0, by omega⟩
      let v1 : Fin n := ⟨1, by omega⟩
      let v2 : Fin n := ⟨2, by omega⟩
      A + B + C = (∑ e ∈ pairsFin n, f e) ∧
      InSpan q n (fun e => f e - (A * edgeInd {v0, v1} e + B * edgeInd {v0, v2} e + C * edgeInd {v1, v2} e)) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
  have h02 : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
  have h12 : v1 ≠ v2 := by simp [v1, v2, Fin.ext_iff]
  have hsum_ind : ∀ e₀ ∈ pairsFin n, (∑ e ∈ pairsFin n, edgeInd e₀ e) = 1 := by
    intro e₀ he₀
    rw [Finset.sum_eq_single e₀]
    · simp [edgeInd]
    · intro e _ hne; simp [edgeInd, hne]
    · intro h; exact absurd he₀ h
  -- Step 1: Eliminate all edges disjoint from `{v0, v1}` using 4-cycles!
  let E_disj := (pairsFin n).filter (fun e => v0 ∉ e ∧ v1 ∉ e)
  let pickPair (e' : Finset (Fin n)) : Fin n × Fin n :=
    if h : e'.card = 2 then
      ((edge_eq_pair h).choose, (edge_eq_pair h).choose_spec.choose)
    else (v0, v1)
  have hpick_spec : ∀ e' ∈ E_disj,
      let p := pickPair e'
      p.1 ≠ p.2 ∧ e' = {p.1, p.2} ∧ p.1 ≠ v0 ∧ p.1 ≠ v1 ∧ p.2 ≠ v0 ∧ p.2 ≠ v1 := by
    intro e' he'
    have h2 : e'.card = 2 := mem_pairsFin_iff.mp (Finset.mem_filter.mp he').1
    have hnot := (Finset.mem_filter.mp he').2
    have hspec := (edge_eq_pair h2).choose_spec.choose_spec
    have hpeq : pickPair e' = ((edge_eq_pair h2).choose, (edge_eq_pair h2).choose_spec.choose) := by
      simp [pickPair, h2]
    rw [hpeq]
    refine ⟨hspec.1, hspec.2,
      fun h => hnot.1 (hspec.2 ▸ by dsimp only at h; rw [← h]; simp),
      fun h => hnot.2 (hspec.2 ▸ by dsimp only at h; rw [← h]; simp),
      fun h => hnot.1 (hspec.2 ▸ by dsimp only at h; rw [← h]; simp),
      fun h => hnot.2 (hspec.2 ▸ by dsimp only at h; rw [← h]; simp)⟩
  let g1 : Finset (Fin n) → ℤ := fun e =>
    ∑ e' ∈ E_disj,
      let p := pickPair e'
      f e' * (edgeInd {p.1, p.2} e + edgeInd {v0, v1} e - edgeInd {p.1, v1} e - edgeInd {v0, p.2} e)
  have hg1_span : InSpan q n g1 := by
    refine inSpan_finset_sum E_disj _ fun e' he' => ?_
    obtain ⟨hxy, _, hx0, hx1, hy0, hy1⟩ := hpick_spec e' he'
    exact inSpan_smul (f e') (four_cycle_inSpan hq hn hx0 hxy hx1 hy0.symm h01 hy1)
  have hg1_sum : (∑ e ∈ pairsFin n, g1 e) = 0 := by
    dsimp only [g1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e' he' => ?_
    obtain ⟨hxy, _, _, hx1, hy0, _⟩ := hpick_spec e' he'
    rw [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair hxy)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair h01)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair hx1)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair hy0.symm))]
    ring
  let f1 : Finset (Fin n) → ℤ := fun e => f e - g1 e
  have hf1_disj : ∀ e ∈ pairsFin n, v0 ∉ e → v1 ∉ e → f1 e = 0 := by
    intro e he h0 h1
    have heE : e ∈ E_disj := Finset.mem_filter.mpr ⟨he, h0, h1⟩
    have hg1e : g1 e = f e := by
      dsimp only [g1]
      rw [Finset.sum_eq_single e]
      · obtain ⟨_, he_eq, _, _, _, _⟩ := hpick_spec e heE
        have hne1 : e ≠ {v0, v1} := fun h => h0 (by rw [h]; simp)
        have hne2 : e ≠ {(pickPair e).1, v1} := fun h => h1 (by rw [h]; simp)
        have hne3 : e ≠ {v0, (pickPair e).2} := fun h => h0 (by rw [h]; simp)
        simp only [edgeInd, he_eq.symm, hne1, hne2, hne3, ↓reduceIte]
        ring
      · intro e' he' hne
        obtain ⟨_, he'_eq, _, _, _, _⟩ := hpick_spec e' he'
        have hne0 : e ≠ {(pickPair e').1, (pickPair e').2} := he'_eq ▸ hne.symm
        have hne1 : e ≠ {v0, v1} := fun h => h0 (by rw [h]; simp)
        have hne2 : e ≠ {(pickPair e').1, v1} := fun h => h1 (by rw [h]; simp)
        have hne3 : e ≠ {v0, (pickPair e').2} := fun h => h0 (by rw [h]; simp)
        simp only [edgeInd, hne0, hne1, hne2, hne3, ↓reduceIte]
        ring
      · intro h; exact absurd heE h
    simp [f1, hg1e]
  -- Step 2: Eliminate `{v1, x}` for all `x ∉ {v0, v1, v2}` using 4-cycles!
  let X3 : Finset (Fin n) := Finset.univ.filter (fun x => x ≠ v0 ∧ x ≠ v1 ∧ x ≠ v2)
  let g2 : Finset (Fin n) → ℤ := fun e =>
    ∑ x ∈ X3, f1 {v1, x} * (edgeInd {v1, x} e + edgeInd {v0, v2} e - edgeInd {v1, v2} e - edgeInd {v0, x} e)
  have hg2_span : InSpan q n g2 := by
    refine inSpan_finset_sum X3 _ fun x hx => ?_
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1, hx2⟩
    exact inSpan_smul (f1 {v1, x}) (four_cycle_inSpan hq hn h01.symm hx1.symm h12 hx0.symm h02 hx2)
  have hg2_sum : (∑ e ∈ pairsFin n, g2 e) = 0 := by
    dsimp only [g2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1, _⟩
    rw [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair hx1.symm)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair h02)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair h12)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair hx0.symm))]
    ring
  let f2 : Finset (Fin n) → ℤ := fun e => f1 e - g2 e
  have hf2_zero : ∀ e ∈ pairsFin n,
      (v0 ∉ e ∧ v1 ∉ e) ∨ (∃ x ∈ X3, e = {v1, x}) → f2 e = 0 := by
    intro e he hcase
    rcases hcase with ⟨h0, h1⟩ | ⟨x₀, hx₀, rfl⟩
    · have hg2e : g2 e = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne1 : e ≠ {v1, x} := fun h => h1 (by rw [h]; simp)
        have hne2 : e ≠ {v0, v2} := fun h => h0 (by rw [h]; simp)
        have hne3 : e ≠ {v1, v2} := fun h => h1 (by rw [h]; simp)
        have hne4 : e ≠ {v0, x} := fun h => h0 (by rw [h]; simp)
        simp [edgeInd, hne1, hne2, hne3, hne4]
      simp [f2, hf1_disj e he h0 h1, hg2e]
    · have hg2e : g2 {v1, x₀} = f1 {v1, x₀} := by
        dsimp only [g2]
        rw [Finset.sum_eq_single x₀]
        · rcases (Finset.mem_filter.mp hx₀).2 with ⟨_, hx1, hx2⟩
          have hne2 : ({v1, x₀} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
            have : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ by simp
            simp [h01.symm, h12] at this
          have hne3 : ({v1, x₀} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
            have : x₀ ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
            simp [hx1, hx2] at this
          have hne4 : ({v1, x₀} : Finset (Fin n)) ≠ {v0, x₀} := fun h => by
            have : v1 ∈ ({v0, x₀} : Finset (Fin n)) := h ▸ by simp
            simp [h01.symm, hx1.symm] at this
          simp [edgeInd, hne2, hne3, hne4]
        · intro x hx hne
          rcases (Finset.mem_filter.mp hx₀).2 with ⟨_, hx₀1, hx₀2⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨_, hx1, _⟩
          have hne1 : ({v1, x₀} : Finset (Fin n)) ≠ {v1, x} := fun h => by
            have : x₀ ∈ ({v1, x} : Finset (Fin n)) := h ▸ by simp
            simp [hx₀1, hne.symm] at this
          have hne2 : ({v1, x₀} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
            have : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ by simp
            simp [h01.symm, h12] at this
          have hne3 : ({v1, x₀} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
            have : x₀ ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
            simp [hx₀1, hx₀2] at this
          have hne4 : ({v1, x₀} : Finset (Fin n)) ≠ {v0, x} := fun h => by
            have : v1 ∈ ({v0, x} : Finset (Fin n)) := h ▸ by simp
            simp [h01.symm, hx1.symm] at this
          simp [edgeInd, hne1, hne2, hne3, hne4]
        · intro h; exact absurd hx₀ h
      simp [f2, hg2e]
  -- Step 3: `f2` is `IsDivisible`, so at every `x ∈ X3`, `deg_{f2}(x) = f2 {v0, x}` is divisible by `q - 1`!
  have hf2_div : IsDivisible q n f2 :=
    isDivisible_sub (isDivisible_sub hf (isDivisible_of_inSpan hg1_span)) (isDivisible_of_inSpan hg2_span)
  have hdiv_x : ∀ x ∈ X3, ((q - 1 : ℕ) : ℤ) ∣ f2 {v0, x} := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1, _⟩
    have hdeg : (∑ e ∈ pairsFin n, if x ∈ e then f2 e else 0) = f2 {v0, x} := by
      have hmem : ({v0, x} : Finset (Fin n)) ∈ pairsFin n :=
        mem_pairsFin_iff.mpr (Finset.card_pair hx0.symm)
      rw [Finset.sum_eq_single {v0, x}]
      · simp
      · intro e he hne
        by_cases hxe : x ∈ e
        · simp only [hxe, ↓reduceIte]
          by_cases h0 : v0 ∈ e
          · exfalso
            obtain ⟨u, v, _, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxe h0
            rcases h0 with rfl | rfl <;> rcases hxe with rfl | rfl
            · exact hx0 rfl
            · exact hne rfl
            · exact hne (Finset.pair_comm x v0)
            · exact hx0 rfl
          · by_cases h1 : v1 ∈ e
            · refine hf2_zero e he (Or.inr ⟨x, hx, ?_⟩)
              obtain ⟨u, v, _, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxe h1
              rcases h1 with rfl | rfl <;> rcases hxe with rfl | rfl
              · exact absurd rfl hx1
              · rfl
              · exact Finset.pair_comm x v1
              · exact absurd rfl hx1
            · exact hf2_zero e he (Or.inl ⟨h0, h1⟩)
        · simp [hxe]
      · intro h; exact absurd hmem h
    rw [← hdeg]
    exact hf2_div.1 x
  -- Subtract `(f2 {v0, x} / (q - 1)) * (q - 1) * (ind {v0, x} - ind {v0, v1})` for each `x ∈ X3`!
  let g3 : Finset (Fin n) → ℤ := fun e =>
    ∑ x ∈ X3, (f2 {v0, x} / ((q - 1 : ℕ) : ℤ)) *
      (((q - 1 : ℕ) : ℤ) * (edgeInd {v0, x} e - edgeInd {v0, v1} e))
  have hg3_span : InSpan q n g3 := by
    refine inSpan_finset_sum X3 _ fun x hx => ?_
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1, _⟩
    exact inSpan_smul _ (adj_edge_diff_mul_inSpan hq hn hx0.symm h01 hx1)
  have hg3_sum : (∑ e ∈ pairsFin n, g3 e) = 0 := by
    dsimp only [g3]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, _, _⟩
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair hx0.symm)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair h01))]
    ring
  let f3 : Finset (Fin n) → ℤ := fun e => f2 e - g3 e
  have hf3_eq_all : ∀ e ∈ pairsFin n,
      f3 e = f3 {v0, v1} * edgeInd {v0, v1} e + f3 {v0, v2} * edgeInd {v0, v2} e +
      f3 {v1, v2} * edgeInd {v1, v2} e := by
    intro e he
    have hne01_02 : ({v0, v1} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
      have : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ by simp
      simp [h01.symm, h12] at this
    have hne01_12 : ({v0, v1} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
      have : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
      simp [h01, h02] at this
    have hne02_12 : ({v0, v2} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
      have : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
      simp [h01, h02] at this
    by_cases he01 : e = {v0, v1}
    · subst he01; simp [edgeInd, hne01_02, hne01_12]
    · by_cases he02 : e = {v0, v2}
      · subst he02; simp [edgeInd, hne01_02.symm, hne02_12]
      · by_cases he12 : e = {v1, v2}
        · subst he12; simp [edgeInd, hne01_12.symm, hne02_12.symm]
        · simp only [edgeInd, he01, he02, he12, ↓reduceIte, mul_zero, add_zero]
          obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
          by_cases h0 : v0 ∈ ({u, v} : Finset (Fin n))
          · have hex : ∃ x ∈ X3, ({u, v} : Finset (Fin n)) = {v0, x} := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h0
              rcases h0 with rfl | rfl
              · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, ?_, ?_⟩, rfl⟩
                · intro h; subst h; exact he01 rfl
                · intro h; subst h; exact he02 rfl
              · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_, ?_⟩, Finset.pair_comm u v0⟩
                · intro h; subst h; exact he01 (Finset.pair_comm v1 v0)
                · intro h; subst h; exact he02 (Finset.pair_comm v2 v0)
            rcases hex with ⟨x₀, hx₀, hpair⟩
            rw [hpair]
            have hg3e : g3 {v0, x₀} = f2 {v0, x₀} := by
              dsimp only [g3]
              rw [Finset.sum_eq_single x₀]
              · have hne0 : ({v0, x₀} : Finset (Fin n)) ≠ {v0, v1} := hpair ▸ he01
                simp only [edgeInd, ↓reduceIte, hne0, sub_zero]
                have hmul := Int.mul_ediv_cancel' (hdiv_x x₀ hx₀)
                linarith
              · intro x _ hne
                have hne0 : ({v0, x₀} : Finset (Fin n)) ≠ {v0, v1} := hpair ▸ he01
                have hne1 : ({v0, x₀} : Finset (Fin n)) ≠ {v0, x} := fun h => by
                  have hx₀_ne0 : x₀ ≠ v0 := (Finset.mem_filter.mp hx₀).2.1
                  have : x₀ ∈ ({v0, x} : Finset (Fin n)) := h ▸ by simp
                  simp [hx₀_ne0, hne.symm] at this
                simp [edgeInd, hne0, hne1]
              · intro h; exact absurd hx₀ h
            simp [f3, hg3e]
          · have hg3e : g3 {u, v} = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              have hne1 : ({u, v} : Finset (Fin n)) ≠ {v0, x} := fun h => h0 (by rw [h]; simp)
              simp [edgeInd, hne1, he01]
            have hf2e : f2 {u, v} = 0 := by
              by_cases h1 : v1 ∈ ({u, v} : Finset (Fin n))
              · refine hf2_zero {u, v} he (Or.inr ?_)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                rcases h1 with rfl | rfl
                · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, huv.symm, ?_⟩, rfl⟩
                  · intro h; subst h; exact h0 (by simp)
                  · intro h; subst h; exact he12 rfl
                · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, huv, ?_⟩, Finset.pair_comm u v1⟩
                  · intro h; subst h; exact h0 (by simp)
                  · intro h; subst h; exact he12 (Finset.pair_comm v2 v1)
              · exact hf2_zero {u, v} he (Or.inl ⟨h0, h1⟩)
            simp [f3, hf2e, hg3e]
  refine ⟨f3 {v0, v1}, f3 {v0, v2}, f3 {v1, v2}, ?_, ?_⟩
  · have hsum_f3 : (∑ e ∈ pairsFin n, f3 e) = ∑ e ∈ pairsFin n, f e := by
      have h1 : (∑ e ∈ pairsFin n, f3 e) = (∑ e ∈ pairsFin n, f2 e) - ∑ e ∈ pairsFin n, g3 e := by
        dsimp only [f3]; exact Finset.sum_sub_distrib _ _
      have h2 : (∑ e ∈ pairsFin n, f2 e) = (∑ e ∈ pairsFin n, f1 e) - ∑ e ∈ pairsFin n, g2 e := by
        dsimp only [f2]; exact Finset.sum_sub_distrib _ _
      have h3 : (∑ e ∈ pairsFin n, f1 e) = (∑ e ∈ pairsFin n, f e) - ∑ e ∈ pairsFin n, g1 e := by
        dsimp only [f1]; exact Finset.sum_sub_distrib _ _
      linarith
    rw [← hsum_f3, Finset.sum_congr rfl hf3_eq_all]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair h01)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair h02)),
      hsum_ind _ (mem_pairsFin_iff.mpr (Finset.card_pair h12))]
    ring
  · have hdiff_span : InSpan q n (fun e => f e - f3 e) := by
      have hsum := inSpan_add (inSpan_add hg1_span hg2_span) hg3_span
      refine inSpan_congr (fun e _ => ?_) hsum
      simp only [f3, f2, f1]; ring
    refine inSpan_congr (fun e he => ?_) hdiff_span
    linarith [hf3_eq_all e he]

/-- **Graver–Jurkat / Wilson Integral `K_q`-Decomposition Theorem on `Fin n` (`n ≥ q + 2`):**
Every `K_q`-divisible `ℤ`-weighted graph on `Fin n` lies in `InSpan q n`. -/
theorem isDivisible_imp_inSpan {q n : ℕ} (hq : 3 ≤ q) (hn : q + 2 ≤ n)
    (f : Finset (Fin n) → ℤ) (hf : IsDivisible q n f) :
    InSpan q n f := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
  have h02 : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
  have h12 : v1 ≠ v2 := by simp [v1, v2, Fin.ext_iff]
  have hne01_02 : ({v0, v1} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
    have : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ by simp
    simp [h01.symm, h12] at this
  have hne01_12 : ({v0, v1} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
    have : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
    simp [h01, h02] at this
  have hne02_12 : ({v0, v2} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
    have : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
    simp [h01, h02] at this
  have he01 : ({v0, v1} : Finset (Fin n)) ∈ pairsFin n := mem_pairsFin_iff.mpr (Finset.card_pair h01)
  have he02 : ({v0, v2} : Finset (Fin n)) ∈ pairsFin n := mem_pairsFin_iff.mpr (Finset.card_pair h02)
  have he12 : ({v1, v2} : Finset (Fin n)) ∈ pairsFin n := mem_pairsFin_iff.mpr (Finset.card_pair h12)
  let tri (A B C : ℤ) : Finset (Fin n) → ℤ := fun e =>
    A * edgeInd {v0, v1} e + B * edgeInd {v0, v2} e + C * edgeInd {v1, v2} e
  have htri_sum : ∀ A B C : ℤ, (∑ e ∈ pairsFin n, tri A B C e) = A + B + C := by
    intro A B C
    have hsub : ({({v0, v1} : Finset (Fin n)), {v0, v2}, {v1, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne01_02, hne01_12]), Finset.sum_insert (by simp [hne02_12]),
        Finset.sum_singleton]
      simp [tri, edgeInd, hne01_02, hne01_12, hne02_12, hne01_02.symm, hne01_12.symm, hne02_12.symm]
      ring
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [tri, edgeInd, hnot.1, hnot.2.1, hnot.2.2]
  have htri_deg0 : ∀ A B C : ℤ, (∑ e ∈ pairsFin n, if v0 ∈ e then tri A B C e else 0) = A + B := by
    intro A B C
    have hsub : ({({v0, v1} : Finset (Fin n)), {v0, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne01_02]), Finset.sum_singleton]
      simp [tri, edgeInd, hne01_02, hne01_12, hne02_12, hne01_02.symm]
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hv0 : v0 ∈ e
      · have hne : e ≠ {v1, v2} := fun h => by
          have : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ hv0
          simp [h01, h02] at this
        simp [hv0, tri, edgeInd, hnot.1, hnot.2, hne]
      · simp [hv0]
  have htri_deg1 : ∀ A B C : ℤ, (∑ e ∈ pairsFin n, if v1 ∈ e then tri A B C e else 0) = A + C := by
    intro A B C
    have hsub : ({({v0, v1} : Finset (Fin n)), {v1, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne01_12]), Finset.sum_singleton]
      simp [tri, edgeInd, hne01_02, hne01_12, hne01_12.symm, hne02_12.symm]
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hv1 : v1 ∈ e
      · have hne : e ≠ {v0, v2} := fun h => by
          have : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ hv1
          simp [h01.symm, h12] at this
        simp [hv1, tri, edgeInd, hnot.1, hnot.2, hne]
      · simp [hv1]
  have htri_deg2 : ∀ A B C : ℤ, (∑ e ∈ pairsFin n, if v2 ∈ e then tri A B C e else 0) = B + C := by
    intro A B C
    have hsub : ({({v0, v2} : Finset (Fin n)), {v1, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton]
      simp [tri, edgeInd, hne02_12, hne01_02.symm, hne01_12.symm, hne02_12.symm]
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hv2 : v2 ∈ e
      · have hne : e ≠ {v0, v1} := fun h => by
          have : v2 ∈ ({v0, v1} : Finset (Fin n)) := h ▸ hv2
          simp [h02.symm, h12.symm] at this
        simp [hv2, tri, edgeInd, hnot.1, hnot.2, hne]
      · simp [hv2]
  have hpush_e0 : ∀ A B C : ℤ, ((q - 1 : ℕ) : ℤ) ∣ B → ((q - 1 : ℕ) : ℤ) ∣ C →
      InSpan q n (fun e => tri A B C e - (A + B + C) * edgeInd {v0, v1} e) := by
    intro A B C hBdvd hCdvd
    rcases hBdvd with ⟨kB, rfl⟩
    rcases hCdvd with ⟨kC, rfl⟩
    have hB := inSpan_smul kB (any_edge_diff_mul_inSpan hq hn he02 he01)
    have hC := inSpan_smul kC (any_edge_diff_mul_inSpan hq hn he12 he01)
    refine inSpan_congr (fun e _ => ?_) (inSpan_add hB hC)
    dsimp only [tri]; ring
  -- Pick one reference `q`-clique `Q₀` and reduce `cliqueInd Q₀` to `tri A₀ B₀ C₀`!
  obtain ⟨Q₀, _, hQ₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simp; omega : q ≤ (Finset.univ : Finset (Fin n)).card)
  have hQ₀_span : InSpan q n (cliqueInd Q₀) := inSpan_cliqueInd hQ₀
  have hQ₀_div : IsDivisible q n (cliqueInd Q₀) := isDivisible_cliqueInd hQ₀
  obtain ⟨A₀, B₀, C₀, hsum0_eq, hQ₀_red⟩ := reduce_to_triangle hq hn (cliqueInd Q₀) hQ₀_div
  have htri0_span : InSpan q n (tri A₀ B₀ C₀) := by
    have := inSpan_sub hQ₀_span hQ₀_red
    exact inSpan_congr (fun e _ => by dsimp only [tri]; ring) this
  have htri0_div : IsDivisible q n (tri A₀ B₀ C₀) := isDivisible_of_inSpan htri0_span
  have hsum0 : A₀ + B₀ + C₀ = (q.choose 2 : ℤ) := by
    have h1 : (∑ e ∈ pairsFin n, cliqueInd Q₀ e) = (q.choose 2 : ℤ) := by
      have hsub : cliqueEdges Q₀ ⊆ pairsFin n := fun e he =>
        mem_pairsFin_iff.mpr (mem_cliqueEdges_iff.mp he).2
      rw [← Finset.sum_subset hsub]
      · trans ∑ _e ∈ cliqueEdges Q₀, (1 : ℤ)
        · exact Finset.sum_congr rfl fun e he => by simp [cliqueInd, he]
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_cliqueEdges, hQ₀]
      · intro e _ hnot; simp [cliqueInd, hnot]
    exact hsum0_eq.trans h1
  -- Reduce `f` itself to `tri A B C`!
  obtain ⟨A, B, C, _, hf_red⟩ := reduce_to_triangle hq hn f hf
  have htri_div : IsDivisible q n (tri A B C) := by
    have h := isDivisible_sub hf (isDivisible_of_inSpan hf_red)
    convert h using 1; ext e; dsimp only [tri]; ring
  have h2c : (2 : ℤ) * (q.choose 2 : ℤ) = (q : ℤ) * ((q - 1 : ℕ) : ℤ) := by
    have hnat : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    exact_mod_cast hnat
  -- Helper: any `IsDivisible q n (tri X Y Z)` with `(q - 1) ∣ X` lies in `InSpan q n`!
  have hcase_div : ∀ X Y Z : ℤ, IsDivisible q n (tri X Y Z) → ((q - 1 : ℕ) : ℤ) ∣ X →
      InSpan q n (tri X Y Z) := by
    intro X Y Z hdiv hX
    have hXY : ((q - 1 : ℕ) : ℤ) ∣ (X + Y) := by rw [← htri_deg0 X Y Z]; exact hdiv.1 v0
    have hXZ : ((q - 1 : ℕ) : ℤ) ∣ (X + Z) := by rw [← htri_deg1 X Y Z]; exact hdiv.1 v1
    have hY : ((q - 1 : ℕ) : ℤ) ∣ Y := by
      have := dvd_sub hXY hX; simpa using this
    have hZ : ((q - 1 : ℕ) : ℤ) ∣ Z := by
      have := dvd_sub hXZ hX; simpa using this
    have hS_d : ((q - 1 : ℕ) : ℤ) ∣ (X + Y + Z) := dvd_add (dvd_add hX hY) hZ
    have hS_c : ((q.choose 2 : ℕ) : ℤ) ∣ (X + Y + Z) := by
      rw [← htri_sum X Y Z]; exact hdiv.2
    have hpush := hpush_e0 X Y Z hY hZ
    have h0_deg0 : ((q - 1 : ℕ) : ℤ) ∣ (A₀ + B₀) := by rw [← htri_deg0]; exact htri0_div.1 v0
    have h0_deg1 : ((q - 1 : ℕ) : ℤ) ∣ (A₀ + C₀) := by rw [← htri_deg1]; exact htri0_div.1 v1
    have h0_deg2 : ((q - 1 : ℕ) : ℤ) ∣ (B₀ + C₀) := by rw [← htri_deg2]; exact htri0_div.1 v2
    have hmain_e0 : InSpan q n (fun e => (X + Y + Z) * edgeInd {v0, v1} e) := by
      rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hc_div : ((q - 1 : ℕ) : ℤ) ∣ (q.choose 2 : ℤ) := by
          refine ⟨(k : ℤ), ?_⟩
          have : (q : ℤ) = 2 * (k : ℤ) := by omega
          nlinarith
        have hA0 : ((q - 1 : ℕ) : ℤ) ∣ A₀ := by
          have h := dvd_sub (hsum0 ▸ hc_div) h0_deg2
          simpa [add_assoc] using h
        have hB0 : ((q - 1 : ℕ) : ℤ) ∣ B₀ := by simpa using dvd_sub h0_deg0 hA0
        have hC0 : ((q - 1 : ℕ) : ℤ) ∣ C₀ := by simpa using dvd_sub h0_deg1 hA0
        have hbase : InSpan q n (fun e => (q.choose 2 : ℤ) * edgeInd {v0, v1} e) := by
          have hp0 := hpush_e0 A₀ B₀ C₀ hB0 hC0
          have hsub := inSpan_sub htri0_span hp0
          refine inSpan_congr (fun e _ => ?_) hsub
          rw [hsum0]; ring
        rcases hS_c with ⟨m, hm⟩
        refine inSpan_congr (fun e _ => by rw [hm]; ring) (inSpan_smul m hbase)
      · have h2B0 : ((q - 1 : ℕ) : ℤ) ∣ (2 * B₀) := by
          have : 2 * B₀ = (A₀ + B₀) + (B₀ + C₀) - (A₀ + C₀) := by ring
          rw [this]; exact dvd_sub (dvd_add h0_deg0 h0_deg2) h0_deg1
        have h2C0 : ((q - 1 : ℕ) : ℤ) ∣ (2 * C₀) := by
          have : 2 * C₀ = (A₀ + C₀) + (B₀ + C₀) - (A₀ + B₀) := by ring
          rw [this]; exact dvd_sub (dvd_add h0_deg1 h0_deg2) h0_deg0
        have hbase2 : InSpan q n (fun e => (2 * (q.choose 2 : ℤ)) * edgeInd {v0, v1} e) := by
          have htri2 : InSpan q n (tri (2 * A₀) (2 * B₀) (2 * C₀)) := by
            refine inSpan_congr (fun e _ => by dsimp only [tri]; ring) (inSpan_smul 2 htri0_span)
          have hp2 := hpush_e0 (2 * A₀) (2 * B₀) (2 * C₀) h2B0 h2C0
          have hsub := inSpan_sub htri2 hp2
          refine inSpan_congr (fun e _ => ?_) hsub
          have : 2 * A₀ + 2 * B₀ + 2 * C₀ = 2 * (q.choose 2 : ℤ) := by linarith
          rw [this]; ring
        rcases hS_c with ⟨m, hm⟩
        rcases hS_d with ⟨t, ht⟩
        have hq1_ne : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
        have hmq : m * (q : ℤ) = 2 * t := by
          have h1 : (q.choose 2 : ℤ) * m = ((q - 1 : ℕ) : ℤ) * t := by linarith
          have h2 : (m * (q : ℤ) - 2 * t) * ((q - 1 : ℕ) : ℤ) = 0 := by
            linear_combination m * h2c.symm + 2 * h1
          have := (mul_eq_zero.mp h2).resolve_right hq1_ne
          linarith
        have hmeven : (2 : ℤ) ∣ m := by
          have hq_odd : (q : ℤ) = 2 * (k : ℤ) + 1 := by omega
          refine ⟨t - m * (k : ℤ), ?_⟩
          linear_combination hmq - m * hq_odd
        rcases hmeven with ⟨m', rfl⟩
        refine inSpan_congr (fun e _ => by rw [hm]; ring) (inSpan_smul m' hbase2)
    have hadd := inSpan_add hpush hmain_e0
    exact inSpan_congr (fun e _ => by ring) hadd
  -- Finish `tri A B C ∈ InSpan q n`!
  have htri_span : InSpan q n (tri A B C) := by
    by_cases hA : ((q - 1 : ℕ) : ℤ) ∣ A
    · exact hcase_div A B C htri_div hA
    · have hAB : ((q - 1 : ℕ) : ℤ) ∣ (A + B) := by rw [← htri_deg0]; exact htri_div.1 v0
      have hAC : ((q - 1 : ℕ) : ℤ) ∣ (A + C) := by rw [← htri_deg1]; exact htri_div.1 v1
      have hBC : ((q - 1 : ℕ) : ℤ) ∣ (B + C) := by rw [← htri_deg2]; exact htri_div.1 v2
      have h2A : ((q - 1 : ℕ) : ℤ) ∣ (2 * A) := by
        have : 2 * A = (A + B) + (A + C) - (B + C) := by ring
        rw [this]; exact dvd_sub (dvd_add hAB hAC) hBC
      rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso
        rcases h2A with ⟨t, ht⟩
        have hq1_odd : ((q - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        rw [hq1_odd] at ht
        have hteven : (2 : ℤ) ∣ t := ⟨(k : ℤ) * t - A, by linear_combination ht⟩
        rcases hteven with ⟨t', rfl⟩
        exact hA ⟨t', by rw [hq1_odd]; linarith⟩
      · have hq1_eq : ((q - 1 : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
        rcases h2A with ⟨t, ht⟩
        rw [hq1_eq] at ht
        have hA_eq : A = (k : ℤ) * t := by linarith
        have ht_odd : ¬ ((2 : ℤ) ∣ t) := fun ⟨u, hu⟩ =>
          hA ⟨u, by rw [hq1_eq, hA_eq, hu]; ring⟩
        have h0_deg2 : ((q - 1 : ℕ) : ℤ) ∣ (B₀ + C₀) := by rw [← htri_deg2]; exact htri0_div.1 v2
        rcases h0_deg2 with ⟨s, hs⟩
        rw [hq1_eq] at hs
        have hc_eq : (q.choose 2 : ℤ) = (2 * (k : ℤ) + 1) * (k : ℤ) := by
          have hq_odd : (q : ℤ) = 2 * (k : ℤ) + 1 := by omega
          rw [hq_odd, hq1_eq] at h2c
          linarith
        have hA0_eq : A₀ = (k : ℤ) * (2 * (k : ℤ) + 1 - 2 * s) := by
          linear_combination hsum0 + hc_eq - hs
        have hdiff_even : (2 : ℤ) ∣ (t - (2 * (k : ℤ) + 1 - 2 * s)) := by
          have hmod : t % 2 = 1 := by
            by_contra hne
            have h0 : t % 2 = 0 := by omega
            exact ht_odd ⟨t / 2, by omega⟩
          exact ⟨(t - 1) / 2 - (k : ℤ) + s, by omega⟩
        rcases hdiff_even with ⟨u, hu⟩
        have hAA0 : ((q - 1 : ℕ) : ℤ) ∣ (A - A₀) :=
          ⟨u, by rw [hq1_eq, hA_eq, hA0_eq]; linear_combination (k : ℤ) * hu⟩
        have hdiff_div : IsDivisible q n (tri (A - A₀) (B - B₀) (C - C₀)) := by
          have h := isDivisible_sub htri_div htri0_div
          convert h using 1; ext e; dsimp only [tri]; ring
        have hdiff_span := hcase_div (A - A₀) (B - B₀) (C - C₀) hdiff_div hAA0
        have hadd := inSpan_add hdiff_span htri0_span
        exact inSpan_congr (fun e _ => by dsimp only [tri]; ring) hadd
  have hfinal := inSpan_add hf_red htri_span
  exact inSpan_congr (fun e _ => by dsimp only [tri]; ring) hfinal

/-- An integral `K_q`-decomposition of an edge set `E_L` on vertex set `V_L`. -/
def IsIntegralKqDecomp {V : Type*} [DecidableEq V] (q : ℕ) (V_L : Finset V)
    (E_L : Finset (Finset V)) (w : Finset V → ℤ) : Prop :=
  ∀ e ∈ V_L.powersetCard 2,
    (∑ Q ∈ V_L.powersetCard q, if e ∈ cliqueEdges Q then w Q else 0) = if e ∈ E_L then 1 else 0

/-- **Graver–Jurkat / Wilson Integral `K_q`-Decomposition Theorem on Any Vertex Type `V`:**
Every `K_q`-divisible simple graph `(E_L, V_L)` with `|V_L| ≥ q + 2` (`q ≥ 3`) admits an integral
`K_q`-decomposition supported on `V_L.powersetCard q`. -/
theorem exists_integral_kq_decomp {V : Type*} [DecidableEq V] {q : ℕ} (hq : 3 ≤ q)
    {V_L : Finset V} (hcard : q + 2 ≤ V_L.card)
    {E_L : Finset (Finset V)} (hSimple : IsSimpleEdgeSet E_L) (hSub : vertsOf E_L ⊆ V_L)
    (hEdgeDiv : q.choose 2 ∣ E_L.card)
    (hDegDiv : ∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) :
    ∃ w : Finset V → ℤ, IsIntegralKqDecomp q V_L E_L w := by
  classical
  set n := V_L.card
  let eEquiv : {x // x ∈ V_L} ≃ Fin n := V_L.equivFin
  let toV (i : Fin n) : V := (eEquiv.symm i).1
  have htoV_mem : ∀ i : Fin n, toV i ∈ V_L := fun i => (eEquiv.symm i).2
  have htoV_inj : Function.Injective toV := fun i j hij => by
    apply eEquiv.symm.injective
    exact Subtype.ext hij
  let pullEdge (e : Finset (Fin n)) : Finset V := e.image toV
  let f : Finset (Fin n) → ℤ := fun e => if pullEdge e ∈ E_L then 1 else 0
  have hpull_inj : Function.Injective pullEdge := Finset.image_injective htoV_inj
  have hE_img : E_L ⊆ (pairsFin n).image pullEdge := by
    intro e he
    have heSub : e ⊆ V_L := fun v hv => hSub (mem_vertsOf_iff.mpr ⟨e, he, hv⟩)
    let e' : Finset (Fin n) := Finset.univ.filter (fun i => toV i ∈ e)
    refine Finset.mem_image.mpr ⟨e', ?_, ?_⟩
    · rw [mem_pairsFin_iff]
      have hbij : e'.image toV = e := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e']
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          let i := eEquiv ⟨v, heSub hv⟩
          have hi : toV i = v := by simp [toV, i]
          exact ⟨i, hi.symm ▸ hv, hi⟩
      rw [← Finset.card_image_of_injective e' htoV_inj, hbij]
      exact hSimple e he
    · ext v
      simp only [pullEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e']
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        let i := eEquiv ⟨v, heSub hv⟩
        have hi : toV i = v := by simp [toV, i]
        exact ⟨i, hi.symm ▸ hv, hi⟩
  have hf_div : IsDivisible q n f := by
    constructor
    · intro i
      have hsum : (∑ e ∈ pairsFin n, if i ∈ e then f e else 0) = (degOf E_L (toV i) : ℤ) := by
        have hfilt : ((pairsFin n).filter (fun e => i ∈ e ∧ pullEdge e ∈ E_L)).image pullEdge =
            E_L.filter (fun e => toV i ∈ e) := by
          ext e
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨e', ⟨_, hi, he'⟩, rfl⟩
            exact ⟨he', Finset.mem_image_of_mem toV hi⟩
          · rintro ⟨he, hv⟩
            obtain ⟨e', he'p, rfl⟩ := Finset.mem_image.mp (hE_img he)
            obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hv
            have : j = i := htoV_inj hji
            subst this
            exact ⟨e', ⟨he'p, hj, he⟩, rfl⟩
        have hcard_eq : ((pairsFin n).filter (fun e => i ∈ e ∧ pullEdge e ∈ E_L)).card =
            degOf E_L (toV i) := by
          unfold degOf
          rw [← hfilt, Finset.card_image_of_injective _ hpull_inj]
        rw [← hcard_eq]
        trans ∑ e ∈ pairsFin n, if i ∈ e ∧ pullEdge e ∈ E_L then (1 : ℤ) else 0
        · refine Finset.sum_congr rfl fun e _ => by
            by_cases h1 : i ∈ e <;> by_cases h2 : pullEdge e ∈ E_L <;> simp [f, h1, h2]
        · simp [Finset.sum_boole]
      rw [hsum]
      exact_mod_cast hDegDiv (toV i) (htoV_mem i)
    · have hsum : (∑ e ∈ pairsFin n, f e) = (E_L.card : ℤ) := by
        have hfilt : ((pairsFin n).filter (fun e => pullEdge e ∈ E_L)).image pullEdge = E_L := by
          ext e
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨e', ⟨_, he'⟩, rfl⟩; exact he'
          · intro he
            obtain ⟨e', he'p, rfl⟩ := Finset.mem_image.mp (hE_img he)
            exact ⟨e', ⟨he'p, he⟩, rfl⟩
        have hcard_eq : ((pairsFin n).filter (fun e => pullEdge e ∈ E_L)).card = E_L.card := by
          calc ((pairsFin n).filter (fun e => pullEdge e ∈ E_L)).card
              = (((pairsFin n).filter (fun e => pullEdge e ∈ E_L)).image pullEdge).card :=
                (Finset.card_image_of_injective _ hpull_inj).symm
            _ = E_L.card := congrArg Finset.card hfilt
        rw [← hcard_eq]
        trans ∑ e ∈ pairsFin n, if pullEdge e ∈ E_L then (1 : ℤ) else 0
        · refine Finset.sum_congr rfl fun e _ => by simp [f]
        · simp [Finset.sum_boole]
      rw [hsum]
      exact_mod_cast hEdgeDiv
  obtain ⟨w, hw⟩ := isDivisible_imp_inSpan hq hcard f hf_div
  let wV : Finset V → ℤ := fun Q =>
    if Q ⊆ V_L then w (Finset.univ.filter (fun i => toV i ∈ Q)) else 0
  refine ⟨wV, fun e he => ?_⟩
  rcases Finset.mem_powersetCard.mp he with ⟨heSub, heCard⟩
  let e' : Finset (Fin n) := Finset.univ.filter (fun i => toV i ∈ e)
  have he'_img : pullEdge e' = e := by
    ext v
    simp only [pullEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e']
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv
      let i := eEquiv ⟨v, heSub hv⟩
      have hi : toV i = v := by simp [toV, i]
      exact ⟨i, hi.symm ▸ hv, hi⟩
  have he'_mem : e' ∈ pairsFin n := by
    rw [mem_pairsFin_iff, ← Finset.card_image_of_injective e' htoV_inj]
    change (pullEdge e').card = 2
    rw [he'_img]; exact heCard
  have hQ_bij : (cliquesFin q n).image pullEdge = V_L.powersetCard q := by
    ext Q
    simp only [Finset.mem_image, mem_cliquesFin_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨Q', hQ'c, rfl⟩
      refine ⟨fun v hv => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact htoV_mem i
      · rw [Finset.card_image_of_injective Q' htoV_inj]; exact hQ'c
    · rintro ⟨hQsub, hQcard⟩
      let Q' : Finset (Fin n) := Finset.univ.filter (fun i => toV i ∈ Q)
      have hQ'img : pullEdge Q' = Q := by
        ext v
        simp only [pullEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Q']
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          let i := eEquiv ⟨v, hQsub hv⟩
          have hi : toV i = v := by simp [toV, i]
          exact ⟨i, hi.symm ▸ hv, hi⟩
      refine ⟨Q', ?_, hQ'img⟩
      rw [← Finset.card_image_of_injective Q' htoV_inj]
      change (pullEdge Q').card = q
      rw [hQ'img]; exact hQcard
  rw [← hQ_bij, Finset.sum_image (fun a _ b _ hab => hpull_inj hab)]
  have hcongr : ∀ Q' ∈ cliquesFin q n,
      (if e ∈ cliqueEdges (pullEdge Q') then wV (pullEdge Q') else 0) =
      w Q' * cliqueInd Q' e' := by
    intro Q' _
    have hQsub : pullEdge Q' ⊆ V_L := fun v hv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact htoV_mem i
    have hfilt_eq : Finset.univ.filter (fun i => toV i ∈ pullEdge Q') = Q' := by
      ext i; simp [pullEdge, htoV_inj.eq_iff]
    have hwV_eq : wV (pullEdge Q') = w Q' := by simp [wV, hQsub, hfilt_eq]
    have hmem_iff : e ∈ cliqueEdges (pullEdge Q') ↔ e' ∈ cliqueEdges Q' := by
      rw [mem_cliqueEdges_iff, mem_cliqueEdges_iff, ← he'_img]
      simp only [pullEdge, Finset.card_image_of_injective _ htoV_inj]
      constructor
      · rintro ⟨hsub, hc⟩
        refine ⟨fun i hi => ?_, hc⟩
        have : toV i ∈ Q'.image toV := hsub (Finset.mem_image_of_mem toV hi)
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this
        exact htoV_inj hji ▸ hj
      · rintro ⟨hsub, hc⟩
        exact ⟨Finset.image_subset_image hsub, hc⟩
    rw [hwV_eq]
    by_cases h : e' ∈ cliqueEdges Q'
    · simp [hmem_iff.mpr h, cliqueInd, h]
    · simp [mt hmem_iff.mp h, cliqueInd, h]
  rw [Finset.sum_congr rfl hcongr, hw e' he'_mem]
  simp [f, he'_img]

end IntegralSpan

end DKPAbsorberBarrier.IntegralDecomp

end
