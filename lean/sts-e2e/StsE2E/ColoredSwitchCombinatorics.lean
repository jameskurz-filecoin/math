module

public import StsE2E.Defs
public import StsE2E.AlternatingCycleAndGurvits
public import StsE2E.MatrixFreedmanPeeling
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Colored Switches, Reversible Rate-1 Moves, and Line-Graph Laplacian (`StsE2E.ColoredSwitchCombinatorics`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Combinatorial and algebraic foundations for Appendix A.1 (and Section 4, Proposition 4.1) of
Paper 18 (`v2`), unifying the ordinary packing law `Ω_i(N)` (`q = 0`) and the colored regular-leave
law `Ω^{reg}_{I,q}(N)` (`q ≥ 0`):

1. **Part 1 — Abstract Two-Partial-Matching Alternating-Path Decomposition (`PartialInv`)**
2. **Part 2 — Packing Laws `Ω_i(N)`, `Ω^{reg}_{I,q}(N)` & Lemma A.1 (`lem:app-colored-switch`)**
3. **Part 3 — Reversible Move List & Rate-1 Endpoint Conservation (Lemma A.2, `lem:app-regular-rates`)**
4. **Part 4 — Line-Graph Laplacian Identity & Square Bound (Lemma A.3, `lem:app-laplacian`)**
-/

@[expose] public section

namespace StsE2E

open Finset Matrix

/-! ### Part 1: Abstract Two-Partial-Matching Alternating-Path Decomposition -/

/-- A partial matching on `V`, represented as a partial involution with no fixed points. -/
@[ext]
structure PartialInv (V : Type*) where
  toFun : V → Option V
  symm : ∀ a b, toFun a = some b → toFun b = some a
  irrefl : ∀ a, toFun a ≠ some a

namespace PartialInv

variable {V : Type*}

lemma symm_iff (f : PartialInv V) (a b : V) : f.toFun a = some b ↔ f.toFun b = some a :=
  ⟨f.symm a b, f.symm b a⟩

lemma inj_some (f : PartialInv V) {a b c : V} (ha : f.toFun a = some c) (hb : f.toFun b = some c) :
    a = b := by
  have ha' := f.symm a c ha
  have hb' := f.symm b c hb
  rw [ha'] at hb'
  exact Option.some.inj hb'

lemma ne_of_eq_some (f : PartialInv V) {a b : V} (h : f.toFun a = some b) : a ≠ b := by
  intro hab; subst hab; exact f.irrefl a h

/-- Degree of `v` in the union of two partial matchings `f` and `g` (in `{0, 1, 2}`). -/
def pairDeg (f g : PartialInv V) (v : V) : ℕ :=
  (if (f.toFun v).isSome then 1 else 0) + (if (g.toFun v).isSome then 1 else 0)

lemma pairDeg_le_two (f g : PartialInv V) (v : V) : pairDeg f g v ≤ 2 := by
  unfold pairDeg; split_ifs <;> omega

lemma pairDeg_eq_one_iff (f g : PartialInv V) (v : V) :
    pairDeg f g v = 1 ↔ (f.toFun v).isSome ≠ (g.toFun v).isSome := by
  unfold pairDeg
  cases hf : (f.toFun v).isSome <;> cases hg : (g.toFun v).isSome <;> simp

lemma pairDeg_comm (f g : PartialInv V) (v : V) : pairDeg f g v = pairDeg g f v := by
  unfold pairDeg; omega

/-- Select `f` when `b = true`, `g` when `b = false`. -/
def stepMap (f g : PartialInv V) (b : Bool) : PartialInv V :=
  if b then f else g

/-- Parity toggle helper for alternating walks. -/
lemma xor_decide_succ (b : Bool) (n : ℕ) :
    xor b (decide ((n + 1) % 2 = 1)) = !(xor b (decide (n % 2 = 1))) := by
  cases b <;> by_cases h : n % 2 = 1
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1]

lemma xor_decide_add (b : Bool) (m n : ℕ) :
    xor (xor b (decide (m % 2 = 1))) (decide (n % 2 = 1)) =
      xor b (decide ((m + n) % 2 = 1)) := by
  cases b <;> by_cases hm : m % 2 = 1 <;> by_cases hn : n % 2 = 1
  · have h1 : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h1]
  · have h1 : (m + n) % 2 = 1 := by omega
    simp [hm, hn, h1]
  · have h1 : (m + n) % 2 = 1 := by omega
    simp [hm, hn, h1]
  · have h1 : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h1]
  · have h1 : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h1]
  · have h1 : (m + n) % 2 = 1 := by omega
    simp [hm, hn, h1]
  · have h1 : (m + n) % 2 = 1 := by omega
    simp [hm, hn, h1]
  · have h1 : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h1]

/-- Alternating walk of length `k` starting from `v`, taking `stepMap f g b` on step 0,
    `stepMap f g (!b)` on step 1, and alternating thereafter. -/
def altWalk (f g : PartialInv V) : Bool → ℕ → V → Option V
  | _, 0, v => some v
  | b, k + 1, v =>
    match (stepMap f g b).toFun v with
    | none => none
    | some u => altWalk f g (!b) k u

lemma altWalk_zero (f g : PartialInv V) (b : Bool) (v : V) :
    altWalk f g b 0 v = some v := rfl

lemma altWalk_one (f g : PartialInv V) (b : Bool) (v : V) :
    altWalk f g b 1 v = (stepMap f g b).toFun v := by
  simp only [altWalk]
  cases (stepMap f g b).toFun v <;> rfl

lemma altWalk_add (f g : PartialInv V) (b : Bool) (j d : ℕ) (v : V) :
    altWalk f g b (j + d) v =
      (altWalk f g b j v).bind (altWalk f g (xor b (decide (j % 2 = 1))) d) := by
  induction j generalizing b v with
  | zero => simp [altWalk]
  | succ j ih =>
    have hadd : j + 1 + d = (j + d) + 1 := by omega
    rw [hadd, altWalk, altWalk]
    cases hs : (stepMap f g b).toFun v with
    | none => rfl
    | some u =>
      dsimp only
      rw [ih (!b) u]
      have hxor : xor (!b) (decide (j % 2 = 1)) = xor b (decide ((j + 1) % 2 = 1)) := by
        cases b <;> by_cases hj : j % 2 = 1
        · have h1 : (j + 1) % 2 = 0 := by omega
          simp [hj, h1]
        · have h1 : (j + 1) % 2 = 1 := by omega
          simp [hj, h1]
        · have h1 : (j + 1) % 2 = 0 := by omega
          simp [hj, h1]
        · have h1 : (j + 1) % 2 = 1 := by omega
          simp [hj, h1]
      rw [hxor]

lemma altWalk_succ_right (f g : PartialInv V) (b : Bool) (k : ℕ) (v : V) :
    altWalk f g b (k + 1) v =
      (altWalk f g b k v).bind (stepMap f g (xor b (decide (k % 2 = 1)))).toFun := by
  rw [altWalk_add f g b k 1 v]
  cases altWalk f g b k v with
  | none => rfl
  | some u => exact altWalk_one f g _ u

lemma altWalk_isSome_mono (f g : PartialInv V) (b : Bool) (v : V) {j k : ℕ} (hjk : j ≤ k)
    (hk : (altWalk f g b k v).isSome) : (altWalk f g b j v).isSome := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [altWalk_add] at hk
  cases hj : altWalk f g b j v with
  | none => simp [hj] at hk
  | some _ => simp

lemma altWalk_rev (f g : PartialInv V) (b : Bool) (k : ℕ) (v w : V)
    (h : altWalk f g b k v = some w) :
    altWalk f g (xor b (decide ((k + 1) % 2 = 1))) k w = some v := by
  induction k generalizing b v w with
  | zero =>
    simp only [altWalk, Option.some.injEq] at h ⊢
    exact h.symm
  | succ k ih =>
    rw [altWalk_succ_right] at h
    cases hu : altWalk f g b k v with
    | none => simp [hu] at h
    | some u =>
      simp only [hu, Option.bind_some] at h
      have hrev_step : (stepMap f g (xor b (decide (k % 2 = 1)))).toFun w = some u :=
        (stepMap f g _).symm u w h
      have hpar1 : xor b (decide ((k + 1 + 1) % 2 = 1)) = xor b (decide (k % 2 = 1)) := by
        have hmod : (k + 1 + 1) % 2 = k % 2 := by omega
        rw [hmod]
      rw [hpar1, altWalk, hrev_step]
      have hpar2 : (!(xor b (decide (k % 2 = 1)))) = xor b (decide ((k + 1) % 2 = 1)) := by
        cases b <;> by_cases hk : k % 2 = 1
        · have h1 : (k + 1) % 2 = 0 := (by omega); simp [hk, h1]
        · have h1 : (k + 1) % 2 = 1 := (by omega); simp [hk, h1]
        · have h1 : (k + 1) % 2 = 0 := (by omega); simp [hk, h1]
        · have h1 : (k + 1) % 2 = 1 := (by omega); simp [hk, h1]
      dsimp only
      rw [hpar2]
      exact ih b v u hu

/-- No alternating walk of odd length can return to its starting vertex. -/
lemma altWalk_odd_ne_self (f g : PartialInv V) :
    ∀ (m : ℕ) (b : Bool) (v : V), altWalk f g b (2 * m + 1) v ≠ some v
  | 0, b, v => by
    rw [Nat.mul_zero, Nat.zero_add, altWalk_one]
    exact (stepMap f g b).irrefl v
  | m + 1, b, v => by
    intro h
    have h2 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    rw [h2, altWalk_succ_right] at h
    cases hu' : altWalk f g b (2 * m + 2) v with
    | none => simp [hu'] at h
    | some u' =>
      simp only [hu', Option.bind_some] at h
      have hpar : xor b (decide ((2 * m + 2) % 2 = 1)) = b := by
        have : (2 * m + 2) % 2 = 0 := by omega
        simp [this]
      rw [hpar] at h
      have hfirst : (stepMap f g b).toFun v = some u' := (stepMap f g b).symm u' v h
      have h2' : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [h2', altWalk, hfirst] at hu'
      exact altWalk_odd_ne_self f g m (!b) u' hu'

/-- An alternating walk starting from a vertex where the opposite matching is `none` never
    repeats any vertex. -/
lemma altWalk_inj_of_none (f g : PartialInv V) (b : Bool) (v : V)
    (hnone : (stepMap f g (!b)).toFun v = none) :
    ∀ {j k : ℕ} {w : V}, j < k → altWalk f g b k v = some w → altWalk f g b j v ≠ some w := by
  intro j
  induction j with
  | zero =>
    intro k w hk hwalk hw0
    simp only [altWalk, Option.some.injEq] at hw0
    subst hw0
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have hrev := altWalk_rev f g b (m + m) v v hwalk
      have hpar : xor b (decide ((m + m + 1) % 2 = 1)) = !b := by
        have : (m + m + 1) % 2 = 1 := by omega
        cases b <;> simp [this]
      rw [hpar] at hrev
      obtain ⟨r, hr⟩ : ∃ r, m + m = r + 1 := ⟨2 * m - 1, by omega⟩
      rw [hr, altWalk, hnone] at hrev
      simp at hrev
    · exact altWalk_odd_ne_self f g m b v hwalk
  | succ j ih =>
    intro k w hk hwalk hjwalk
    obtain ⟨d, hd⟩ : ∃ d, k = (j + 1) + d := ⟨k - (j + 1), by omega⟩
    have hd_pos : 0 < d := by omega
    rw [hd, altWalk_add, hjwalk, Option.bind_some] at hwalk
    set bj := xor b (decide ((j + 1) % 2 = 1))
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      rw [altWalk_succ_right] at hjwalk
      cases hu1 : altWalk f g b j v with
      | none => simp [hu1] at hjwalk
      | some u1 =>
        simp only [hu1, Option.bind_some] at hjwalk
        have hpar_j : xor b (decide (j % 2 = 1)) = !bj := by
          dsimp only [bj]
          cases b <;> by_cases hj : j % 2 = 1
          · have h1 : (j + 1) % 2 = 0 := (by omega); simp [hj, h1]
          · have h1 : (j + 1) % 2 = 1 := (by omega); simp [hj, h1]
          · have h1 : (j + 1) % 2 = 0 := (by omega); simp [hj, h1]
          · have h1 : (j + 1) % 2 = 1 := (by omega); simp [hj, h1]
        rw [hpar_j] at hjwalk
        have hk1 : k = (k - 1) + 1 := by omega
        have hwalk_k : altWalk f g b k v = some w := by
          rw [hd, altWalk_add, altWalk_succ_right, hu1, Option.bind_some, hpar_j, hjwalk]
          exact hwalk
        rw [hk1, altWalk_succ_right] at hwalk_k
        cases hu2 : altWalk f g b (k - 1) v with
        | none => simp [hu2] at hwalk_k
        | some u2 =>
          simp only [hu2, Option.bind_some] at hwalk_k
          have hpar_k : xor b (decide ((k - 1) % 2 = 1)) = !bj := by
            dsimp only [bj]
            have hmod : (k - 1) % 2 = j % 2 := by omega
            rw [hmod]
            cases b <;> by_cases hj : j % 2 = 1
            · have h1 : (j + 1) % 2 = 0 := (by omega); simp [hj, h1]
            · have h1 : (j + 1) % 2 = 1 := (by omega); simp [hj, h1]
            · have h1 : (j + 1) % 2 = 0 := (by omega); simp [hj, h1]
            · have h1 : (j + 1) % 2 = 1 := (by omega); simp [hj, h1]
          rw [hpar_k] at hwalk_k
          have hu_eq : u1 = u2 := (stepMap f g (!bj)).inj_some hjwalk hwalk_k
          rw [← hu_eq] at hu2
          exact ih (by omega) hu2 hu1
    · exact altWalk_odd_ne_self f g m bj w hwalk

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- From a vertex where `stepMap (!b)` is `none`, the alternating walk must terminate within
    `Fintype.card V` steps. -/
lemma altWalk_card_eq_none (f g : PartialInv V) (b : Bool) (v : V)
    (hnone : (stepMap f g (!b)).toFun v = none) :
    altWalk f g b (Fintype.card V) v = none := by
  by_contra hne
  have hsome : ∀ k ≤ Fintype.card V, (altWalk f g b k v).isSome := fun k hk =>
    altWalk_isSome_mono f g b v hk (Option.isSome_iff_ne_none.mpr hne)
  let φ : Fin (Fintype.card V + 1) → V := fun k =>
    (altWalk f g b k.1 v).get (hsome k.1 (Nat.le_of_lt_succ k.2))
  have hinj : Function.Injective φ := by
    intro i j hij
    by_contra hne_ij
    have hget_i : altWalk f g b i.1 v = some (φ i) := (Option.some_get _).symm
    have hget_j : altWalk f g b j.1 v = some (φ j) := (Option.some_get _).symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
    · exact altWalk_inj_of_none f g b v hnone hlt (by rw [hget_j, ← hij]) hget_i
    · exact altWalk_inj_of_none f g b v hnone hgt (by rw [hget_i, hij]) hget_j
  have hle := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- Length of the maximal alternating walk from `v` starting with `stepMap f g b`. -/
noncomputable def pathLen (f g : PartialInv V) (b : Bool) (v : V) : ℕ :=
  ((Finset.range (Fintype.card V + 1)).filter (fun k => (altWalk f g b k v).isSome)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [altWalk]⟩⟩

omit [DecidableEq V] in
lemma pathLen_isSome (f g : PartialInv V) (b : Bool) (v : V) :
    (altWalk f g b (pathLen f g b v) v).isSome := by
  have hmem := Finset.max'_mem
    ((Finset.range (Fintype.card V + 1)).filter (fun k => (altWalk f g b k v).isSome))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [altWalk]⟩⟩
  exact (Finset.mem_filter.mp hmem).2

omit [DecidableEq V] in
lemma pathLen_lt_card (f g : PartialInv V) (b : Bool) (v : V)
    (hnone : (stepMap f g (!b)).toFun v = none) :
    pathLen f g b v < Fintype.card V := by
  have hmem := Finset.max'_mem
    ((Finset.range (Fintype.card V + 1)).filter (fun k => (altWalk f g b k v).isSome))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [altWalk]⟩⟩
  have hle : pathLen f g b v ≤ Fintype.card V :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
  have hne : pathLen f g b v ≠ Fintype.card V := by
    intro heq
    have hs := pathLen_isSome f g b v
    rw [heq, altWalk_card_eq_none f g b v hnone] at hs
    simp at hs
  omega

omit [DecidableEq V] in
lemma pathLen_succ_eq_none (f g : PartialInv V) (b : Bool) (v : V)
    (hnone : (stepMap f g (!b)).toFun v = none) :
    altWalk f g b (pathLen f g b v + 1) v = none := by
  by_contra hne
  have hlt := pathLen_lt_card f g b v hnone
  have hmem : pathLen f g b v + 1 ∈
      (Finset.range (Fintype.card V + 1)).filter (fun k => (altWalk f g b k v).isSome) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Option.isSome_iff_ne_none.mpr hne⟩
  have hle := Finset.le_max' _ _ hmem
  dsimp only [pathLen] at hle
  omega

omit [DecidableEq V] in
lemma pathLen_pos_of_some (f g : PartialInv V) (b : Bool) (v : V)
    (hsome : (stepMap f g b).toFun v ≠ none) :
    1 ≤ pathLen f g b v := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hmem : 1 ∈
      (Finset.range (Fintype.card V + 1)).filter (fun k => (altWalk f g b k v).isSome) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      rw [altWalk_one]; exact Option.isSome_iff_ne_none.mpr hsome⟩
  exact Finset.le_max' _ _ hmem

/-- Starting parity for a degree-1 vertex `v`: `true` if `f v` is `some`, `false` otherwise. -/
def startDir (f : PartialInv V) (v : V) : Bool := (f.toFun v).isSome

omit [Fintype V] [DecidableEq V] in
lemma stepMap_not_startDir_eq_none (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    (stepMap f g (!(startDir f v))).toFun v = none := by
  rw [pairDeg_eq_one_iff] at hdeg
  unfold startDir stepMap
  cases hf : f.toFun v <;> cases hg : g.toFun v <;> simp_all

omit [Fintype V] [DecidableEq V] in
lemma stepMap_startDir_ne_none (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    (stepMap f g (startDir f v)).toFun v ≠ none := by
  rw [pairDeg_eq_one_iff] at hdeg
  unfold startDir stepMap
  cases hf : f.toFun v <;> cases hg : g.toFun v <;> simp_all

/-- The opposite endpoint of the alternating path starting at `v` (for `pairDeg f g v = 1`). -/
noncomputable def otherEnd (f g : PartialInv V) (v : V) : V :=
  (altWalk f g (startDir f v) (pathLen f g (startDir f v) v) v).get
    (pathLen_isSome f g (startDir f v) v)

omit [DecidableEq V] in
lemma otherEnd_spec (f g : PartialInv V) (v : V) :
    altWalk f g (startDir f v) (pathLen f g (startDir f v) v) v = some (otherEnd f g v) :=
  (Option.some_get _).symm

omit [DecidableEq V] in
lemma otherEnd_ne_self (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    otherEnd f g v ≠ v := by
  have hnone := stepMap_not_startDir_eq_none f g v hdeg
  have hpos := pathLen_pos_of_some f g (startDir f v) v (stepMap_startDir_ne_none f g v hdeg)
  intro heq
  have hwalk := otherEnd_spec f g v
  rw [heq] at hwalk
  exact altWalk_inj_of_none f g (startDir f v) v hnone hpos hwalk rfl

omit [DecidableEq V] in
lemma pairDeg_otherEnd (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    pairDeg f g (otherEnd f g v) = 1 := by
  set b := startDir f v
  set L := pathLen f g b v
  set w := otherEnd f g v
  have hnone := stepMap_not_startDir_eq_none f g v hdeg
  have hpos := pathLen_pos_of_some f g b v (stepMap_startDir_ne_none f g v hdeg)
  have hwalk : altWalk f g b L v = some w := otherEnd_spec f g v
  have hsucc_none : altWalk f g b (L + 1) v = none := pathLen_succ_eq_none f g b v hnone
  rw [altWalk_succ_right, hwalk, Option.bind_some] at hsucc_none
  have hrev := altWalk_rev f g b L v w hwalk
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [hL', altWalk] at hrev
  cases hstep : (stepMap f g (xor b (decide ((L' + 1 + 1) % 2 = 1)))).toFun w with
  | none => rw [hstep] at hrev; simp at hrev
  | some u =>
    have hpar_eq : xor b (decide ((L' + 1 + 1) % 2 = 1)) = !(xor b (decide (L % 2 = 1))) := by
      rw [hL']
      cases b <;> by_cases h : L' % 2 = 1
      · have h1 : (L' + 1 + 1) % 2 = 1 := by omega
        have h2 : (L' + 1) % 2 = 0 := by omega
        simp [h1, h2]
      · have h1 : (L' + 1 + 1) % 2 = 0 := by omega
        have h2 : (L' + 1) % 2 = 1 := by omega
        simp [h1, h2]
      · have h1 : (L' + 1 + 1) % 2 = 1 := by omega
        have h2 : (L' + 1) % 2 = 0 := by omega
        simp [h1, h2]
      · have h1 : (L' + 1 + 1) % 2 = 0 := by omega
        have h2 : (L' + 1) % 2 = 1 := by omega
        simp [h1, h2]
    rw [hpar_eq] at hstep
    rw [pairDeg_eq_one_iff]
    cases hdir : xor b (decide (L % 2 = 1))
    · rw [hdir] at hsucc_none hstep
      simp only [stepMap, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hsucc_none hstep
      simp [hsucc_none, hstep]
    · rw [hdir] at hsucc_none hstep
      simp only [stepMap, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hsucc_none hstep
      simp [hsucc_none, hstep]

omit [DecidableEq V] in
lemma startDir_otherEnd (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    startDir f (otherEnd f g v) =
      xor (startDir f v) (decide ((pathLen f g (startDir f v) v + 1) % 2 = 1)) := by
  set b := startDir f v
  set L := pathLen f g b v
  set w := otherEnd f g v
  have hnone := stepMap_not_startDir_eq_none f g v hdeg
  have hpos := pathLen_pos_of_some f g b v (stepMap_startDir_ne_none f g v hdeg)
  have hwalk : altWalk f g b L v = some w := otherEnd_spec f g v
  have hsucc_none : altWalk f g b (L + 1) v = none := pathLen_succ_eq_none f g b v hnone
  rw [altWalk_succ_right, hwalk, Option.bind_some] at hsucc_none
  have hrev := altWalk_rev f g b L v w hwalk
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [hL', altWalk] at hrev
  have hstep_ne : (stepMap f g (xor b (decide ((L + 1) % 2 = 1)))).toFun w ≠ none := by
    rw [hL']
    intro h0; rw [h0] at hrev; simp at hrev
  unfold startDir
  cases hdir : xor b (decide ((L + 1) % 2 = 1))
  · rw [hdir] at hstep_ne
    have hdir2 : xor b (decide (L % 2 = 1)) = true := by
      have hx := xor_decide_succ b L
      rw [hdir] at hx; cases h : xor b (decide (L % 2 = 1)) <;> simp_all
    rw [hdir2] at hsucc_none
    simp only [stepMap, ↓reduceIte] at hsucc_none
    simp [hsucc_none]
  · rw [hdir] at hstep_ne
    simp only [stepMap, ↓reduceIte] at hstep_ne
    exact Option.isSome_iff_ne_none.mpr hstep_ne

omit [DecidableEq V] in
lemma pathLen_otherEnd (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    pathLen f g (startDir f (otherEnd f g v)) (otherEnd f g v) =
      pathLen f g (startDir f v) v := by
  set b := startDir f v
  set L := pathLen f g b v
  set w := otherEnd f g v
  have hdir_w := startDir_otherEnd f g v hdeg
  have hwalk := otherEnd_spec f g v
  have hrev := altWalk_rev f g b L v w hwalk
  rw [← hdir_w] at hrev
  have hge : L ≤ pathLen f g (startDir f w) w := by
    have hlt := pathLen_lt_card f g b v (stepMap_not_startDir_eq_none f g v hdeg)
    have hmem : L ∈ (Finset.range (Fintype.card V + 1)).filter
        (fun k => (altWalk f g (startDir f w) k w).isSome) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [hrev]; rfl⟩
    exact Finset.le_max' _ _ hmem
  have hsucc : altWalk f g (startDir f w) (L + 1) w = none := by
    rw [altWalk_succ_right, hrev, Option.bind_some]
    have hpar : xor (startDir f w) (decide (L % 2 = 1)) = !b := by
      change xor (startDir f (otherEnd f g v)) (decide (L % 2 = 1)) = !b
      rw [hdir_w]
      change xor (xor b (decide ((L + 1) % 2 = 1))) (decide (L % 2 = 1)) = !b
      rw [xor_decide_add]
      have hmod : (L + 1 + L) % 2 = 1 := by omega
      rw [hmod]; cases b <;> rfl
    rw [hpar]
    exact stepMap_not_startDir_eq_none f g v hdeg
  by_contra hne
  have hgt : L + 1 ≤ pathLen f g (startDir f w) w := by omega
  have hs := altWalk_isSome_mono f g (startDir f w) w hgt (pathLen_isSome f g (startDir f w) w)
  rw [hsucc] at hs
  simp at hs

omit [DecidableEq V] in
lemma otherEnd_involutive (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    otherEnd f g (otherEnd f g v) = v := by
  have hwalk := otherEnd_spec f g v
  have hrev := altWalk_rev f g (startDir f v) (pathLen f g (startDir f v) v) v (otherEnd f g v) hwalk
  rw [← startDir_otherEnd f g v hdeg, ← pathLen_otherEnd f g v hdeg] at hrev
  have hspec := otherEnd_spec f g (otherEnd f g v)
  rw [hrev] at hspec
  exact Option.some.inj hspec.symm

/-- The vertex set of the alternating path starting at `v` (for `pairDeg f g v = 1`). -/
noncomputable def pathVerts (f g : PartialInv V) (v : V) : Finset V :=
  (Finset.range (pathLen f g (startDir f v) v + 1)).biUnion fun k =>
    (altWalk f g (startDir f v) k v).toFinset

lemma mem_pathVerts_iff (f g : PartialInv V) (v u : V) :
    u ∈ pathVerts f g v ↔
      ∃ k ≤ pathLen f g (startDir f v) v, altWalk f g (startDir f v) k v = some u := by
  unfold pathVerts
  simp only [Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, h⟩; exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, h⟩; exact ⟨k, hk, h⟩

lemma self_mem_pathVerts (f g : PartialInv V) (v : V) : v ∈ pathVerts f g v :=
  (mem_pathVerts_iff f g v v).mpr ⟨0, Nat.zero_le _, rfl⟩

lemma otherEnd_mem_pathVerts (f g : PartialInv V) (v : V) : otherEnd f g v ∈ pathVerts f g v :=
  (mem_pathVerts_iff f g v _).mpr ⟨pathLen f g (startDir f v) v, le_rfl, otherEnd_spec f g v⟩

/-- `pathVerts f g v` is closed under both `f` and `g`. -/
lemma pathVerts_closed (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    ∀ u ∈ pathVerts f g v, ∀ (c : Bool) (u' : V),
      (stepMap f g c).toFun u = some u' → u' ∈ pathVerts f g v := by
  intro u hu c u' hstep
  obtain ⟨k, hk, hwalk⟩ := (mem_pathVerts_iff f g v u).mp hu
  set b := startDir f v
  set L := pathLen f g b v
  have hnone := stepMap_not_startDir_eq_none f g v hdeg
  by_cases hc : c = xor b (decide (k % 2 = 1))
  · have hk1 : altWalk f g b (k + 1) v = some u' := by
      rw [altWalk_succ_right, hwalk, Option.bind_some, ← hc, hstep]
    have hkle : k + 1 ≤ L := by
      by_contra hgt
      have heq : k = L := by omega
      rw [heq, pathLen_succ_eq_none f g b v hnone] at hk1
      simp at hk1
    exact (mem_pathVerts_iff f g v u').mpr ⟨k + 1, hkle, hk1⟩
  · have hc' : c = !(xor b (decide (k % 2 = 1))) := by
      cases c <;> cases h : xor b (decide (k % 2 = 1)) <;> simp_all
    cases k with
    | zero =>
      simp only [altWalk, Option.some.injEq] at hwalk
      subst hwalk
      simp only [Nat.zero_mod, zero_ne_one, decide_false, Bool.xor_false] at hc'
      rw [hc', hnone] at hstep
      simp at hstep
    | succ k' =>
      rw [altWalk_succ_right] at hwalk
      cases hprev : altWalk f g b k' v with
      | none => simp [hprev] at hwalk
      | some p =>
        simp only [hprev, Option.bind_some] at hwalk
        have hpar : xor b (decide (k' % 2 = 1)) = c := by
          rw [hc']
          cases b <;> by_cases h : k' % 2 = 1
          · have h1 : (k' + 1) % 2 = 0 := (by omega); simp [h, h1]
          · have h1 : (k' + 1) % 2 = 1 := (by omega); simp [h, h1]
          · have h1 : (k' + 1) % 2 = 0 := (by omega); simp [h, h1]
          · have h1 : (k' + 1) % 2 = 1 := (by omega); simp [h, h1]
        rw [hpar] at hwalk
        have hpu' : p = u' := (stepMap f g c).inj_some hwalk ((stepMap f g c).symm u u' hstep)
        rw [← hpu']
        exact (mem_pathVerts_iff f g v p).mpr ⟨k', by change k' ≤ L; omega, hprev⟩

/-- Every vertex in `pathVerts f g v` other than `v` and `otherEnd f g v` has degree `2`. -/
lemma pathVerts_interior_deg_two (f g : PartialInv V) (v : V) (_hdeg : pairDeg f g v = 1)
    {u : V} (hu : u ∈ pathVerts f g v) (hne1 : u ≠ v) (hne2 : u ≠ otherEnd f g v) :
    pairDeg f g u = 2 := by
  obtain ⟨k, hk, hwalk⟩ := (mem_pathVerts_iff f g v u).mp hu
  set b := startDir f v
  set L := pathLen f g b v
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, altWalk] at hwalk
    exact hne1 (Option.some.inj hwalk).symm
  have hk_lt : k < L := by
    by_contra hge
    have : k = L := by omega
    rw [this, otherEnd_spec] at hwalk
    exact hne2 (Option.some.inj hwalk).symm
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hwalk_prev := hwalk
  rw [altWalk_succ_right] at hwalk_prev
  cases hp : altWalk f g b k' v with
  | none => simp [hp] at hwalk_prev
  | some p =>
    simp only [hp, Option.bind_some] at hwalk_prev
    have hback : (stepMap f g (xor b (decide (k' % 2 = 1)))).toFun u = some p :=
      (stepMap f g _).symm p u hwalk_prev
    have hfwd_some : (altWalk f g b (k' + 2) v).isSome :=
      altWalk_isSome_mono f g b v (by omega) (pathLen_isSome f g b v)
    rw [altWalk_succ_right, hwalk, Option.bind_some] at hfwd_some
    have hpar_opp : xor b (decide ((k' + 1) % 2 = 1)) = !(xor b (decide (k' % 2 = 1))) := by
      cases b <;> by_cases h : k' % 2 = 1
      · have h1 : (k' + 1) % 2 = 0 := (by omega); simp [h, h1]
      · have h1 : (k' + 1) % 2 = 1 := (by omega); simp [h, h1]
      · have h1 : (k' + 1) % 2 = 0 := (by omega); simp [h, h1]
      · have h1 : (k' + 1) % 2 = 1 := (by omega); simp [h, h1]
    rw [hpar_opp] at hfwd_some
    unfold pairDeg
    cases hdir : xor b (decide (k' % 2 = 1))
    · rw [hdir] at hback hfwd_some
      simp only [stepMap, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hback hfwd_some
      simp [hback, hfwd_some]
    · rw [hdir] at hback hfwd_some
      simp only [stepMap, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hback hfwd_some
      simp [hback, hfwd_some]

lemma pathVerts_otherEnd_eq (f g : PartialInv V) (v : V) (hdeg : pairDeg f g v = 1) :
    pathVerts f g (otherEnd f g v) = pathVerts f g v := by
  set b := startDir f v
  set L := pathLen f g b v
  set w := otherEnd f g v
  have hdir_w := startDir_otherEnd f g v hdeg
  have hlen_w := pathLen_otherEnd f g v hdeg
  ext u
  rw [mem_pathVerts_iff, mem_pathVerts_iff, hlen_w]
  constructor
  · rintro ⟨k, hk, hwalk⟩
    change k ≤ L at hk
    have hLk : L = (L - k) + k := by omega
    have htotal : altWalk f g b L v = some w := otherEnd_spec f g v
    rw [hLk, altWalk_add] at htotal
    cases hmid : altWalk f g b (L - k) v with
    | none => simp [hmid] at htotal
    | some m =>
      simp only [hmid, Option.bind_some] at htotal
      have hrev := altWalk_rev f g _ k m w htotal
      have hpar : xor (xor b (decide ((L - k) % 2 = 1))) (decide ((k + 1) % 2 = 1)) = startDir f w := by
        rw [hdir_w, xor_decide_add]
        have hmod : (L - k + (k + 1)) % 2 = (L + 1) % 2 := by omega
        rw [hmod]
      rw [hpar, hwalk] at hrev
      exact ⟨L - k, by change L - k ≤ L; omega, by rw [hmid, Option.some.inj hrev]⟩
  · rintro ⟨k, hk, hwalk⟩
    change k ≤ L at hk
    have hLk : L = k + (L - k) := by omega
    have htotal : altWalk f g b L v = some w := otherEnd_spec f g v
    rw [hLk, altWalk_add, hwalk, Option.bind_some] at htotal
    have hrev := altWalk_rev f g _ (L - k) u w htotal
    have hpar : xor (xor b (decide (k % 2 = 1))) (decide ((L - k + 1) % 2 = 1)) = startDir f w := by
      rw [hdir_w, xor_decide_add]
      have hmod : (k + (L - k + 1)) % 2 = (L + 1) % 2 := by omega
      rw [hmod]
    rw [hpar] at hrev
    exact ⟨L - k, by change L - k ≤ L; omega, hrev⟩

lemma pathVerts_eq_of_mem_deg_one (f g : PartialInv V) {v₁ v₂ : V}
    (h1 : pairDeg f g v₁ = 1) (h2 : pairDeg f g v₂ = 1) (hmem : v₂ ∈ pathVerts f g v₁) :
    v₂ = v₁ ∨ v₂ = otherEnd f g v₁ := by
  by_contra h
  push Not at h
  have htwo := pathVerts_interior_deg_two f g v₁ h1 hmem h.1 h.2
  omega

lemma pathVerts_disjoint_or_eq (f g : PartialInv V) {v₁ v₂ : V}
    (h1 : pairDeg f g v₁ = 1) (h2 : pairDeg f g v₂ = 1) :
    pathVerts f g v₁ = pathVerts f g v₂ ∨ Disjoint (pathVerts f g v₁) (pathVerts f g v₂) := by
  by_cases hdisj : Disjoint (pathVerts f g v₁) (pathVerts f g v₂)
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨u, hu1, hu2⟩ := hdisj
    have hsub : ∀ k, ∀ w, altWalk f g (startDir f v₂) k v₂ = some w →
        w ∈ pathVerts f g v₁ → v₂ ∈ pathVerts f g v₁ := by
      intro k
      induction k with
      | zero =>
        intro w hw hmem
        simp only [altWalk, Option.some.injEq] at hw
        rwa [hw]
      | succ k ih =>
        intro w hw hmem
        rw [altWalk_succ_right] at hw
        cases hp : altWalk f g (startDir f v₂) k v₂ with
        | none => simp [hp] at hw
        | some p =>
          simp only [hp, Option.bind_some] at hw
          have hp_mem : p ∈ pathVerts f g v₁ :=
            pathVerts_closed f g v₁ h1 w hmem _ p ((stepMap f g _).symm p w hw)
          exact ih p hp hp_mem
    obtain ⟨k, _, hwalk⟩ := (mem_pathVerts_iff f g v₂ u).mp hu2
    have hv2_mem : v₂ ∈ pathVerts f g v₁ := hsub k u hwalk hu1
    rcases pathVerts_eq_of_mem_deg_one f g h1 h2 hv2_mem with rfl | rfl
    · rfl
    · exact (pathVerts_otherEnd_eq f g v₁ h1).symm

/-- Swapping `f` and `g` on a set `C` that is closed under both `f` and `g`. -/
def swapOn (f g : PartialInv V) (C : Finset V)
    (hC : ∀ u ∈ C, ∀ (c : Bool) (u' : V), (stepMap f g c).toFun u = some u' → u' ∈ C) :
    PartialInv V where
  toFun v := if v ∈ C then g.toFun v else f.toFun v
  symm := by
    intro a b h
    by_cases ha : a ∈ C
    · simp only [ha, ↓reduceIte] at h
      have hb : b ∈ C := hC a ha false b h
      simp only [hb, ↓reduceIte]
      exact g.symm a b h
    · simp only [ha, ↓reduceIte] at h
      have hb : b ∉ C := fun hbC => ha (hC b hbC true a (f.symm a b h))
      simp only [hb, ↓reduceIte]
      exact f.symm a b h
  irrefl := by
    intro a
    by_cases ha : a ∈ C
    · simp only [ha, ↓reduceIte]; exact g.irrefl a
    · simp only [ha, ↓reduceIte]; exact f.irrefl a

omit [Fintype V] in
lemma swapOn_pairDeg_eq (f g : PartialInv V) (C : Finset V)
    (hC : ∀ u ∈ C, ∀ (c : Bool) (u' : V), (stepMap f g c).toFun u = some u' → u' ∈ C)
    (v : V) :
    let f' := swapOn f g C hC
    let g' := swapOn g f C (fun u hu c u' hs => by
      have : (stepMap f g (!c)).toFun u = some u' := by cases c <;> exact hs
      exact hC u hu (!c) u' this)
    pairDeg f' g' v = pairDeg f g v := by
  intro f' g'
  unfold pairDeg f' g' swapOn
  by_cases hv : v ∈ C
  · simp [hv]; omega
  · simp [hv]

lemma swapOn_pathVerts_eq (f g : PartialInv V) (C : Finset V)
    (hC : ∀ u ∈ C, ∀ (c : Bool) (u' : V), (stepMap f g c).toFun u = some u' → u' ∈ C)
    (v : V) (hdeg : pairDeg f g v = 1) :
    let f' := swapOn f g C hC
    let g' := swapOn g f C (fun u hu c u' hs => by
      have : (stepMap f g (!c)).toFun u = some u' := by cases c <;> exact hs
      exact hC u hu (!c) u' this)
    pathVerts f' g' v = pathVerts f g v := by
  intro f' g'
  have hwalk_eq : ∀ (k : ℕ) (b : Bool) (u : V),
      altWalk f' g' (if u ∈ C then !b else b) k u = altWalk f g b k u := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro b u
      rw [altWalk, altWalk]
      by_cases hu : u ∈ C
      · simp only [hu, ↓reduceIte]
        have hstep : (stepMap f' g' (!b)).toFun u = (stepMap f g b).toFun u := by
          cases b <;> simp [stepMap, f', g', swapOn, hu]
        rw [hstep]
        cases hs : (stepMap f g b).toFun u with
        | none => rfl
        | some u' =>
          have hu' : u' ∈ C := hC u hu b u' hs
          have h1 := ih (!b) u'
          simp only [hu', ↓reduceIte, Bool.not_not] at h1
          simpa [Bool.not_not] using h1
      · simp only [hu, ↓reduceIte]
        have hstep : (stepMap f' g' b).toFun u = (stepMap f g b).toFun u := by
          cases b <;> simp [stepMap, f', g', swapOn, hu]
        rw [hstep]
        cases hs : (stepMap f g b).toFun u with
        | none => rfl
        | some u' =>
          have hu' : u' ∉ C := fun hmem => hu (hC u' hmem b u ((stepMap f g b).symm u u' hs))
          have h1 := ih (!b) u'
          simp only [hu', ↓reduceIte] at h1
          exact h1
  have hdir : startDir f' v = if v ∈ C then !(startDir f v) else startDir f v := by
    unfold startDir f' swapOn
    by_cases hv : v ∈ C
    · simp only [hv, ↓reduceIte]
      rw [pairDeg_eq_one_iff] at hdeg
      cases hf : (f.toFun v).isSome <;> cases hg : (g.toFun v).isSome <;> simp_all
    · simp [hv]
  have hlen : pathLen f' g' (startDir f' v) v = pathLen f g (startDir f v) v := by
    unfold pathLen
    congr 1; ext k
    simp only [Finset.mem_filter, hdir, hwalk_eq]
  ext u
  rw [mem_pathVerts_iff, mem_pathVerts_iff, hlen, hdir]
  simp only [hwalk_eq]

end PartialInv

/-! ### Part 2: Packing Laws `Ω_i(N)`, `Ω^{reg}_{I,q}(N)` & Lemma A.1 (`lem:app-colored-switch`) -/

/-- `Ω_i(N)`: partial Steiner triple systems on `Fin N` with exactly `i` blocks. -/
abbrev PackingLevel (N i : ℕ) : Type :=
  { P : Finset (Finset (Fin N)) // IsPartialSTS N P ∧ P.card = i }

/-- Exact cardinality `a_i = |Ω_i(N)|`. -/
noncomputable def packingCount (N i : ℕ) : ℕ :=
  Fintype.card (PackingLevel N i)

/-- A `q`-colored packing on `Fin N` at level `i`: a partial STS `P ∈ Ω_i(N)` together with `q`
    pairwise edge-disjoint numbered perfect matchings in the leave of `P`. -/
@[ext]
structure ColoredPacking (N i q : ℕ) where
  P : PackingLevel N i
  M : Fin q → PerfectMatching (leaveGraph N P.1)
  disj : IsDisjointPmTuple (leaveGraph N P.1) q M

noncomputable instance fintypeColoredPacking (N i q : ℕ) : Fintype (ColoredPacking N i q) :=
  Fintype.ofInjective
    (fun ω : ColoredPacking N i q => (ω.P, fun t : Fin q => (ω.M t).mate))
    (fun ω₁ ω₂ h => by
      have hP : ω₁.P = ω₂.P := congrArg Prod.fst h
      cases ω₁ with | mk P₁ M₁ d₁ =>
      cases ω₂ with | mk P₂ M₂ d₂ =>
      dsimp only at hP
      subst hP
      have hM : M₁ = M₂ := by
        funext t
        exact PerfectMatching.ext (congrFun (congrArg Prod.snd h) t)
      subst hM; rfl)

lemma ColoredPacking.eq_of_P_M {N i q : ℕ} {ω₁ ω₂ : ColoredPacking N i q}
    (hP : ω₁.P.1 = ω₂.P.1) (hM : ∀ t a, (ω₁.M t).mate a = (ω₂.M t).mate a) :
    ω₁ = ω₂ := by
  have hP' : ω₁.P = ω₂.P := Subtype.ext hP
  cases ω₁ with | mk P₁ M₁ d₁ =>
  cases ω₂ with | mk P₂ M₂ d₂ =>
  dsimp only at hP' hM
  subst hP'
  have hM' : M₁ = M₂ := funext fun t => PerfectMatching.ext (funext (hM t))
  subst hM'; rfl

/-- Remaining leave graph `C` of a `q`-colored packing: pairs uncovered by `P` and by every `M_t`. -/
def coloredLeaveGraph {N i q : ℕ} (ω : ColoredPacking N i q) : SimpleGraph (Fin N) where
  Adj u v := (leaveGraph N ω.P.1).Adj u v ∧ ∀ t : Fin q, (ω.M t).mate u ≠ v
  symm := ⟨fun u v ⟨huv, hM⟩ =>
    ⟨(leaveGraph N ω.P.1).adj_symm huv, fun t h => hM t (by rw [← h, (ω.M t).involutive])⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => (leaveGraph N ω.P.1).loopless.irrefl u h⟩

instance decidableColoredLeaveAdj {N i q : ℕ} (ω : ColoredPacking N i q) :
    DecidableRel (coloredLeaveGraph ω).Adj := fun u v => by
  unfold coloredLeaveGraph; infer_instance

/-- Remaining leave adjacency matrix `A` (symmetric, zero-diagonal, `{0,1}`-valued). -/
noncomputable def leaveAdjMat {N i q : ℕ} (ω : ColoredPacking N i q) :
    Matrix (Fin N) (Fin N) ℝ :=
  graphAdjMat (coloredLeaveGraph ω)

lemma leaveAdjMat_symm {N i q : ℕ} (ω : ColoredPacking N i q) (u v : Fin N) :
    leaveAdjMat ω u v = leaveAdjMat ω v u := by
  classical
  simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply]
  have hiff : (coloredLeaveGraph ω).Adj u v ↔ (coloredLeaveGraph ω).Adj v u :=
    (coloredLeaveGraph ω).adj_comm u v
  simp [hiff]

lemma leaveAdjMat_diag {N i q : ℕ} (ω : ColoredPacking N i q) (u : Fin N) :
    leaveAdjMat ω u u = 0 := by
  classical
  simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply, SimpleGraph.irrefl, ↓reduceIte]

lemma leaveAdjMat_zero_or_one {N i q : ℕ} (ω : ColoredPacking N i q) (u v : Fin N) :
    leaveAdjMat ω u v = 0 ∨ leaveAdjMat ω u v = 1 := by
  classical
  simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply]
  split_ifs <;> simp

lemma leaveAdjMat_row_sum {N i q : ℕ} (ω : ColoredPacking N i q) (u : Fin N) :
    ∑ v : Fin N, leaveAdjMat ω u v = ((coloredLeaveGraph ω).degree u : ℝ) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  trans ∑ v : Fin N, if v ∈ (coloredLeaveGraph ω).neighborFinset u then (1 : ℝ) else 0
  · apply Finset.sum_congr rfl; intro v _
    simp [leaveAdjMat, graphAdjMat, SimpleGraph.mem_neighborFinset]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `Ω^{reg}_{I,q}(N)`: `q`-colored packings whose uncolored leave `leaveGraph N P` is `H`-regular. -/
abbrev ColoredRegularConfig (N I H q : ℕ) : Type :=
  { ω : ColoredPacking N I q // ∀ v : Fin N, (leaveGraph N ω.P.1).degree v = H }

lemma coloredLeave_degree_eq {N i q : ℕ} (ω : ColoredPacking N i q) (v : Fin N) :
    (coloredLeaveGraph ω).degree v + q = (leaveGraph N ω.P.1).degree v := by
  classical
  set matched : Finset (Fin N) := Finset.univ.image (fun t : Fin q => (ω.M t).mate v)
  have hm_card : matched.card = q := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by
      by_contra hne; exact ω.disj t₁ t₂ hne v h), Finset.card_fin]
  have hpart : (coloredLeaveGraph ω).neighborFinset v ∪ matched =
      (leaveGraph N ω.P.1).neighborFinset v := by
    ext u
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, matched, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨t, rfl⟩)
      · exact h.1
      · exact (ω.M t).adj v
    · intro h
      by_cases hex : ∃ t : Fin q, (ω.M t).mate v = u
      · exact Or.inr hex
      · push Not at hex; exact Or.inl ⟨h, hex⟩
  have hdisj : Disjoint ((coloredLeaveGraph ω).neighborFinset v) matched := by
    rw [Finset.disjoint_left]
    intro u hu hm
    rw [SimpleGraph.mem_neighborFinset] at hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
    exact hu.2 t rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← hpart, Finset.card_union_of_disjoint hdisj, hm_card]

lemma coloredRegular_leave_degree {N I H q : ℕ} (ω : ColoredRegularConfig N I H q) (v : Fin N) :
    (coloredLeaveGraph ω.1).degree v = H - q := by
  have h := coloredLeave_degree_eq ω.1 v
  rw [ω.2 v] at h
  omega

/-- Exact total degree sum of the leave graph of any `i`-block partial STS on `Fin N`:
    `∑_v deg(v) = N * (N - 1) - 6 * i`. -/
lemma leaveGraph_sum_degrees {N i : ℕ} (P : PackingLevel N i) :
    ∑ v : Fin N, (leaveGraph N P.1).degree v + 6 * i = N * (N - 1) := by
  classical
  set allPairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  set leavePairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => (leaveGraph N P.1).Adj p.1 p.2)
  set covPairs : Finset (Fin N × Fin N) :=
    P.1.biUnion (fun B => (B ×ˢ B).filter (fun p => p.1 ≠ p.2))
  have hall_card : allPairs.card = N * (N - 1) := by
    have h1 : allPairs = Finset.offDiag (Finset.univ : Finset (Fin N)) := by
      ext ⟨u, v⟩; simp [allPairs, Finset.mem_offDiag]
    rw [h1, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases N with
    | zero => simp
    | succ m =>
      have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        calc (m + 1) * (m + 1) - (m + 1) = (m + 1) * m + (m + 1) - (m + 1) := by ring_nf
          _ = (m + 1) * m := Nat.add_sub_cancel _ _
      simpa using this
  have hleave_card : leavePairs.card = ∑ v : Fin N, (leaveGraph N P.1).degree v := by
    let emb : (Σ _ : Fin N, Fin N) ↪ Fin N × Fin N :=
      ⟨fun s => (s.1, s.2), fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; rw [h.1, h.2]⟩
    have h1 : leavePairs = (Finset.univ.sigma (fun v => (leaveGraph N P.1).neighborFinset v)).map emb := by
      ext ⟨u, v⟩
      simp only [leavePairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma, SimpleGraph.mem_neighborFinset, emb]
      constructor
      · intro h; exact ⟨⟨u, v⟩, h, rfl⟩
      · rintro ⟨⟨a, b⟩, h, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
    rw [h1, Finset.card_map, Finset.card_sigma]
    exact Finset.sum_congr rfl fun v _ => SimpleGraph.card_neighborFinset_eq_degree _ _
  have hcov_card : covPairs.card = 6 * i := by
    rw [Finset.card_biUnion]
    · have heach : ∀ B ∈ P.1, ((B ×ˢ B).filter (fun p => p.1 ≠ p.2)).card = 6 := by
        intro B hB
        have h1 : (B ×ˢ B).filter (fun p => p.1 ≠ p.2) = B.offDiag := by
          ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]; tauto
        rw [h1, Finset.offDiag_card, P.2.1.1 B hB]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, P.2.2, mul_comm]
    · intro B₁ hB₁ B₂ hB₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
      exact hne (isPartialSTS_unique_block P.2.1 h1.2 hB₁ h1.1.1 h1.1.2 hB₂ h2.1.1 h2.1.2)
  have hunion : leavePairs ∪ covPairs = allPairs := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, leavePairs, covPairs, allPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product]
    constructor
    · rintro (h | ⟨B, _, ⟨_, _⟩, hne⟩)
      · exact h.1
      · exact hne
    · intro hne
      by_cases hex : ∃ B ∈ P.1, u ∈ B ∧ v ∈ B
      · rcases hex with ⟨B, hB, hu, hv⟩; exact Or.inr ⟨B, hB, ⟨hu, hv⟩, hne⟩
      · push Not at hex; exact Or.inl ⟨hne, fun B hB ⟨hu, hv⟩ => hex B hB hu hv⟩
  have hdisj : Disjoint leavePairs covPairs := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [leavePairs, covPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_product] at h1 h2
    rcases h2 with ⟨B, hB, ⟨hu, hv⟩, _⟩
    exact h1.2 B hB ⟨hu, hv⟩
  rw [← hleave_card, ← hcov_card, ← Finset.card_union_of_disjoint hdisj, hunion, hall_card]

lemma coloredLeave_sum_entries {N i q : ℕ} (ω : ColoredPacking N i q) :
    ∑ u : Fin N, ∑ v : Fin N, leaveAdjMat ω u v =
      (N * (N - 1) - 6 * i - N * q : ℕ) := by
  have hsum : ∑ u : Fin N, ∑ v : Fin N, leaveAdjMat ω u v =
      ((∑ u : Fin N, (coloredLeaveGraph ω).degree u : ℕ) : ℝ) := by
    simp_rw [leaveAdjMat_row_sum, Nat.cast_sum]
  rw [hsum]
  congr 1
  have hdeg := fun u => coloredLeave_degree_eq ω u
  have h1 : ∑ u : Fin N, (coloredLeaveGraph ω).degree u + N * q =
      ∑ u : Fin N, (leaveGraph N ω.P.1).degree u := by
    calc ∑ u : Fin N, (coloredLeaveGraph ω).degree u + N * q
        = ∑ u : Fin N, ((coloredLeaveGraph ω).degree u + q) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ = ∑ u : Fin N, (leaveGraph N ω.P.1).degree u := Finset.sum_congr rfl fun u _ => hdeg u
  have h2 := leaveGraph_sum_degrees ω.P
  omega

/-- Canonical equivalence `PackingLevel N i ≃ ColoredPacking N i 0`. -/
def packingLevelEquivColoredZero (N i : ℕ) : PackingLevel N i ≃ ColoredPacking N i 0 where
  toFun P := ⟨P, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  invFun ω := ω.P
  left_inv _ := rfl
  right_inv ω := by
    rcases ω with ⟨P, M, d⟩
    have hM : (fun t : Fin 0 => Fin.elim0 t) = M := by funext t; exact Fin.elim0 t
    cases hM; rfl

/-- The augmented vertex set `Fin N ⊕ Fin q` for colored link matchings. -/
abbrev AugV (N q : ℕ) : Type := Fin N ⊕ Fin q

/-- The augmented link matching `M̂_y` (omitting the unique ordinary or colored triple through
    `{y, z}`) as a `PartialInv (AugV N q)`. -/
noncomputable def hatLink {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) :
    PartialInv (AugV N q) where
  toFun := fun x => by
    classical
    exact match x with
    | Sum.inl u =>
      if hu : u = y ∨ u = z then none
      else if hord : ∃ v : Fin N, v ≠ y ∧ v ≠ z ∧ ({y, u, v} : Finset (Fin N)) ∈ ω.P.1 then
        some (Sum.inl hord.choose)
      else if hcol : ∃ t : Fin q, (ω.M t).mate y = u then
        some (Sum.inr hcol.choose)
      else none
    | Sum.inr t =>
      if (ω.M t).mate y = z then none
      else some (Sum.inl ((ω.M t).mate y))
  symm := by
    classical
    intro a b hab
    cases a with
    | inl u =>
      dsimp only at hab
      by_cases hu : u = y ∨ u = z
      · simp only [hu, ↓reduceDIte] at hab; simp at hab
      · simp only [hu, ↓reduceDIte] at hab
        by_cases hord : ∃ v : Fin N, v ≠ y ∧ v ≠ z ∧ ({y, u, v} : Finset (Fin N)) ∈ ω.P.1
        · simp only [hord, ↓reduceDIte] at hab
          have hspec := hord.choose_spec
          set v := hord.choose
          have hb : b = Sum.inl v := (Option.some.inj hab).symm
          subst hb
          dsimp only
          have hv : ¬(v = y ∨ v = z) := by push Not; exact ⟨hspec.1, hspec.2.1⟩
          have huv : u ≠ y ∧ u ≠ z := by push Not at hu; exact hu
          have hblock : ({y, v, u} : Finset (Fin N)) ∈ ω.P.1 := by
            have hset : ({y, v, u} : Finset (Fin N)) = {y, u, v} := by
              ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [hset]; exact hspec.2.2
          have hord' : ∃ w : Fin N, w ≠ y ∧ w ≠ z ∧ ({y, v, w} : Finset (Fin N)) ∈ ω.P.1 :=
            ⟨u, huv.1, huv.2, hblock⟩
          simp only [hv, ↓reduceDIte, hord']
          congr 1; congr 1
          have hspec' := hord'.choose_spec
          have hBeq := isPartialSTS_unique_block ω.P.2.1 hspec.1.symm hspec'.2.2
            (by simp) (by simp) hblock (by simp) (by simp)
          have hmem : hord'.choose ∈ ({y, v, u} : Finset (Fin N)) := by rw [← hBeq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact (hspec'.1 h1).elim
          · have hcard : ({y, v, hord'.choose} : Finset (Fin N)).card = 3 :=
              ω.P.2.1.1 _ hspec'.2.2
            rw [h2] at hcard
            have hle : ({y, v, v} : Finset (Fin N)).card ≤ 2 := by
              have : ({y, v, v} : Finset (Fin N)) = {y, v} := by ext w; simp
              rw [this]; exact Finset.card_le_two
            omega
          · exact h3
        · simp only [hord, ↓reduceDIte] at hab
          by_cases hcol : ∃ t : Fin q, (ω.M t).mate y = u
          · simp only [hcol, ↓reduceDIte] at hab
            have hspec := hcol.choose_spec
            set t := hcol.choose
            have hb : b = Sum.inr t := (Option.some.inj hab).symm
            subst hb
            dsimp only
            have huz : u ≠ z := by push Not at hu; exact hu.2
            simp only [hspec, huz, ↓reduceIte]
          · simp only [hcol, ↓reduceDIte] at hab; simp at hab
    | inr t =>
      dsimp only at hab
      by_cases htz : (ω.M t).mate y = z
      · simp only [htz, ↓reduceIte] at hab; simp at hab
      · simp only [htz, ↓reduceIte] at hab
        set u := (ω.M t).mate y
        have hb : b = Sum.inl u := (Option.some.inj hab).symm
        subst hb
        dsimp only
        have huy : u ≠ y := (ω.M t).ne_self y
        have hu : ¬(u = y ∨ u = z) := by push Not; exact ⟨huy, htz⟩
        have hno_ord : ¬∃ v : Fin N, v ≠ y ∧ v ≠ z ∧ ({y, u, v} : Finset (Fin N)) ∈ ω.P.1 := by
          rintro ⟨v, _, _, hmem⟩
          exact ((ω.M t).adj y).2 _ hmem ⟨by simp, by simp [u]⟩
        have hcol : ∃ t' : Fin q, (ω.M t').mate y = u := ⟨t, rfl⟩
        simp only [hu, ↓reduceDIte, hno_ord, hcol]
        congr 1; congr 1
        by_contra hne_t
        exact ω.disj hcol.choose t hne_t y (by exact hcol.choose_spec)
  irrefl := by
    classical
    intro a ha
    cases a with
    | inl u =>
      dsimp only at ha
      by_cases hu : u = y ∨ u = z
      · simp only [hu, ↓reduceDIte] at ha; simp at ha
      · simp only [hu, ↓reduceDIte] at ha
        by_cases hord : ∃ v : Fin N, v ≠ y ∧ v ≠ z ∧ ({y, u, v} : Finset (Fin N)) ∈ ω.P.1
        · simp only [hord, ↓reduceDIte] at ha
          have hspec := hord.choose_spec
          have hu_eq : hord.choose = u := Sum.inl.inj (Option.some.inj ha)
          have hcard : ({y, u, hord.choose} : Finset (Fin N)).card = 3 := ω.P.2.1.1 _ hspec.2.2
          rw [hu_eq] at hcard
          have hle : ({y, u, u} : Finset (Fin N)).card ≤ 2 := by
            have : ({y, u, u} : Finset (Fin N)) = {y, u} := by ext w; simp
            rw [this]; exact Finset.card_le_two
          omega
        · simp only [hord, ↓reduceDIte] at ha
          by_cases hcol : ∃ t : Fin q, (ω.M t).mate y = u
          · simp only [hcol, ↓reduceDIte] at ha; simp at ha
          · simp only [hcol, ↓reduceDIte] at ha; simp at ha
    | inr t =>
      dsimp only at ha
      by_cases htz : (ω.M t).mate y = z
      · simp only [htz, ↓reduceIte] at ha; simp at ha
      · simp only [htz, ↓reduceIte] at ha; simp at ha

/-- Lemma A.1(ii): Every color point `inr t` has degree `0` (if `y` and `z` are matched in `M_t`)
    or `2` (otherwise) in `hatLink ω y z ∪ hatLink ω z y`. Never an endpoint! -/
theorem colored_switch_color_deg {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (_hyz : y ≠ z) (t : Fin q) :
    PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) (Sum.inr t) =
      if (ω.M t).mate y = z then 0 else 2 := by
  have hiff : (ω.M t).mate z = y ↔ (ω.M t).mate y = z :=
    ⟨fun h => by rw [← h, (ω.M t).involutive], fun h => by rw [← h, (ω.M t).involutive]⟩
  unfold PartialInv.pairDeg hatLink
  dsimp only
  by_cases h : (ω.M t).mate y = z
  · have h' : (ω.M t).mate z = y := hiff.mpr h
    simp [h, h']
  · have h' : (ω.M t).mate z ≠ y := fun h0 => h (hiff.mp h0)
    simp [h, h']

lemma colored_switch_anchor_deg {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) :
    PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) (Sum.inl y) = 0 ∧
    PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) (Sum.inl z) = 0 := by
  unfold PartialInv.pairDeg hatLink
  simp

lemma hatLink_triple_yz_deg_zero {N i q : ℕ} (ω : ColoredPacking N i q) {y z w : Fin N}
    (hwy : w ≠ y) (hwz : w ≠ z) (hblock : ({y, z, w} : Finset (Fin N)) ∈ ω.P.1) :
    (hatLink ω y z).toFun (Sum.inl w) = none ∧ (hatLink ω z y).toFun (Sum.inl w) = none := by
  classical
  constructor
  · unfold hatLink; dsimp only
    have hw : ¬(w = y ∨ w = z) := by push Not; exact ⟨hwy, hwz⟩
    simp only [hw, ↓reduceDIte]
    have hno1 : ¬∃ v : Fin N, v ≠ y ∧ v ≠ z ∧ ({y, w, v} : Finset (Fin N)) ∈ ω.P.1 := by
      rintro ⟨v, hvy, hvz, hmem⟩
      have hBeq := isPartialSTS_unique_block ω.P.2.1 hwy.symm hmem (by simp) (by simp)
        hblock (by simp) (by simp)
      have hvmem : v ∈ ({y, z, w} : Finset (Fin N)) := by rw [← hBeq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
      rcases hvmem with h1 | h2 | h3
      · exact hvy h1
      · exact hvz h2
      · have hc : ({y, w, v} : Finset (Fin N)).card = 3 := ω.P.2.1.1 _ hmem
        rw [h3] at hc
        have hle : ({y, w, w} : Finset (Fin N)).card ≤ 2 := by
          have : ({y, w, w} : Finset (Fin N)) = {y, w} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        omega
    have hno2 : ¬∃ t : Fin q, (ω.M t).mate y = w := by
      rintro ⟨t, ht⟩
      have hadj := (ω.M t).adj y
      rw [ht] at hadj
      exact hadj.2 _ hblock ⟨by simp, by simp⟩
    simp [hno1, hno2]
  · unfold hatLink; dsimp only
    have hw : ¬(w = z ∨ w = y) := by push Not; exact ⟨hwz, hwy⟩
    simp only [hw, ↓reduceDIte]
    have hno1 : ¬∃ v : Fin N, v ≠ z ∧ v ≠ y ∧ ({z, w, v} : Finset (Fin N)) ∈ ω.P.1 := by
      rintro ⟨v, hvz, hvy, hmem⟩
      have hBeq := isPartialSTS_unique_block ω.P.2.1 hwz.symm hmem (by simp) (by simp)
        hblock (by simp) (by simp)
      have hvmem : v ∈ ({y, z, w} : Finset (Fin N)) := by rw [← hBeq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
      rcases hvmem with h1 | h2 | h3
      · exact hvy h1
      · exact hvz h2
      · have hc : ({z, w, v} : Finset (Fin N)).card = 3 := ω.P.2.1.1 _ hmem
        rw [h3] at hc
        have hle : ({z, w, w} : Finset (Fin N)).card ≤ 2 := by
          have : ({z, w, w} : Finset (Fin N)) = {z, w} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        omega
    have hno2 : ¬∃ t : Fin q, (ω.M t).mate z = w := by
      rintro ⟨t, ht⟩
      have hadj := (ω.M t).adj z
      rw [ht] at hadj
      exact hadj.2 _ hblock ⟨by simp, by simp⟩
    simp [hno1, hno2]

lemma hatLink_inl_isNone_iff {N i q : ℕ} (ω : ColoredPacking N i q) {y z w : Fin N}
    (_hyz : y ≠ z) (hwy : w ≠ y) (hwz : w ≠ z) (hnot : ({y, z, w} : Finset (Fin N)) ∉ ω.P.1) :
    (hatLink ω y z).toFun (Sum.inl w) = none ↔ (coloredLeaveGraph ω).Adj y w := by
  classical
  unfold hatLink; dsimp only
  have hw : ¬(w = y ∨ w = z) := by push Not; exact ⟨hwy, hwz⟩
  simp only [hw, ↓reduceDIte]
  constructor
  · intro h
    have hno_ord : ¬∃ v : Fin N, v ≠ y ∧ v ≠ z ∧ ({y, w, v} : Finset (Fin N)) ∈ ω.P.1 := by
      intro hex; simp [hex] at h
    have hno_col : ¬∃ t : Fin q, (ω.M t).mate y = w := by
      intro hex; simp [hno_ord, hex] at h
    refine ⟨⟨hwy.symm, ?_⟩, fun t ht => hno_col ⟨t, ht⟩⟩
    intro B hBP ⟨hyB, hwB⟩
    have hcard : B.card = 3 := ω.P.2.1.1 B hBP
    have hsub : ({y, w} : Finset (Fin N)) ⊆ B := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hdiff_card : (B \ {y, w}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hwy.symm]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff_card
    have hv_mem : v ∈ B \ {y, w} := by rw [hv]; exact Finset.mem_singleton_self v
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    push Not at hv_mem
    have hBeq : B = {y, w, v} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_cases hx2 : x ∈ ({y, w} : Finset (Fin N))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢; tauto
        · have hx' : x ∈ B \ {y, w} := Finset.mem_sdiff.mpr ⟨hx, hx2⟩
          rw [hv, Finset.mem_singleton] at hx'
          simp [hx']
      · rw [hcard]; exact Finset.card_le_three
    rw [hBeq] at hBP
    by_cases hvz : v = z
    · rw [hvz] at hBP
      have hset : ({y, w, z} : Finset (Fin N)) = {y, z, w} := by ext x; simp; tauto
      rw [hset] at hBP; exact hnot hBP
    · exact hno_ord ⟨v, hv_mem.2.1, hvz, hBP⟩
  · intro hadj
    have hno_ord : ¬∃ v : Fin N, v ≠ y ∧ v ≠ z ∧ ({y, w, v} : Finset (Fin N)) ∈ ω.P.1 := by
      rintro ⟨v, _, _, hmem⟩; exact hadj.1.2 _ hmem ⟨by simp, by simp⟩
    have hno_col : ¬∃ t : Fin q, (ω.M t).mate y = w := by
      rintro ⟨t, ht⟩; exact hadj.2 t ht
    simp [hno_ord, hno_col]

/-- Lemma A.1(iii): An ordinary vertex `w ∉ {y, z}` is an endpoint of a nontrivial alternating path
    iff `A_{yw} ≠ A_{zw}`. -/
theorem colored_switch_ordinary_endpoint_iff {N i q : ℕ} (ω : ColoredPacking N i q) {y z w : Fin N}
    (hyz : y ≠ z) (hwy : w ≠ y) (hwz : w ≠ z) :
    PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) (Sum.inl w) = 1 ↔
      leaveAdjMat ω y w ≠ leaveAdjMat ω z w := by
  classical
  by_cases hblock : ({y, z, w} : Finset (Fin N)) ∈ ω.P.1
  · have ⟨hno_y, hno_z⟩ := hatLink_triple_yz_deg_zero ω hwy hwz hblock
    have hAy : ¬(coloredLeaveGraph ω).Adj y w := fun h => h.1.2 _ hblock ⟨by simp, by simp⟩
    have hAz : ¬(coloredLeaveGraph ω).Adj z w := fun h => h.1.2 _ hblock ⟨by simp, by simp⟩
    simp [PartialInv.pairDeg, hno_y, hno_z, leaveAdjMat, graphAdjMat, hAy, hAz]
  · have hblock' : ({z, y, w} : Finset (Fin N)) ∉ ω.P.1 := by
      have hset : ({z, y, w} : Finset (Fin N)) = {y, z, w} := by ext x; simp; tauto
      rwa [hset]
    have hy := hatLink_inl_isNone_iff ω hyz hwy hwz hblock
    have hz := hatLink_inl_isNone_iff ω hyz.symm hwz hwy hblock'
    rw [PartialInv.pairDeg_eq_one_iff]
    simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply]
    by_cases hay : (coloredLeaveGraph ω).Adj y w <;>
    by_cases haz : (coloredLeaveGraph ω).Adj z w
    · have h1 := hy.mpr hay; have h2 := hz.mpr haz; simp [h1, h2, hay, haz]
    · have h1 := hy.mpr hay
      have h2 : (hatLink ω z y).toFun (Sum.inl w) ≠ none := fun h => haz (hz.mp h)
      simp [h1, Option.isSome_iff_ne_none.mpr h2, hay, haz]
    · have h1 : (hatLink ω y z).toFun (Sum.inl w) ≠ none := fun h => hay (hy.mp h)
      have h2 := hz.mpr haz
      simp [Option.isSome_iff_ne_none.mpr h1, h2, hay, haz]
    · have h1 : (hatLink ω y z).toFun (Sum.inl w) ≠ none := fun h => hay (hy.mp h)
      have h2 : (hatLink ω z y).toFun (Sum.inl w) ≠ none := fun h => haz (hz.mp h)
      simp [Option.isSome_iff_ne_none.mpr h1, Option.isSome_iff_ne_none.mpr h2, hay, haz]

/-- A subset `C ⊆ AugV N q` is *switch-closed* for `(ω, y, z)` if every vertex in `C` has degree
    `≥ 1` in `hatLink ω y z ∪ hatLink ω z y` and `C` is closed under both link matchings. -/
def IsSwitchClosed {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) (C : Finset (AugV N q)) :
    Prop :=
  (∀ u ∈ C, 1 ≤ PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) u) ∧
  (∀ u ∈ C, ∀ (c : Bool) (u' : AugV N q),
    (PartialInv.stepMap (hatLink ω y z) (hatLink ω z y) c).toFun u = some u' → u' ∈ C)

lemma isSwitchClosed_not_mem_anchors {N i q : ℕ} {ω : ColoredPacking N i q} {y z : Fin N}
    {C : Finset (AugV N q)} (hC : IsSwitchClosed ω y z C) :
    Sum.inl y ∉ C ∧ Sum.inl z ∉ C := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hC.1 _ h; rw [(colored_switch_anchor_deg ω y z).1] at this; omega
  · have := hC.1 _ h; rw [(colored_switch_anchor_deg ω y z).2] at this; omega

lemma isSwitchClosed_not_mem_yz_triple {N i q : ℕ} {ω : ColoredPacking N i q} {y z w : Fin N}
    {C : Finset (AugV N q)} (hC : IsSwitchClosed ω y z C)
    (hwy : w ≠ y) (hwz : w ≠ z) (hblock : ({y, z, w} : Finset (Fin N)) ∈ ω.P.1) :
    Sum.inl w ∉ C := by
  intro hwC
  have ⟨h1, h2⟩ := hatLink_triple_yz_deg_zero ω hwy hwz hblock
  have hdeg := hC.1 _ hwC
  simp [PartialInv.pairDeg, h1, h2] at hdeg

lemma isSwitchClosed_not_mem_yz_color {N i q : ℕ} {ω : ColoredPacking N i q} {y z : Fin N}
    (hyz : y ≠ z) {C : Finset (AugV N q)} (hC : IsSwitchClosed ω y z C)
    {t : Fin q} (ht : (ω.M t).mate y = z) :
    Sum.inr t ∉ C := by
  intro htC
  have hdeg := hC.1 _ htC
  rw [colored_switch_color_deg ω hyz t] at hdeg
  simp only [ht, ↓reduceIte] at hdeg
  omega

lemma pathVerts_isSwitchClosed {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    {v : AugV N q} (hdeg : PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) v = 1) :
    IsSwitchClosed ω y z (PartialInv.pathVerts (hatLink ω y z) (hatLink ω z y) v) := by
  refine ⟨?_, PartialInv.pathVerts_closed (hatLink ω y z) (hatLink ω z y) v hdeg⟩
  intro u hu
  by_cases h1 : u = v
  · rw [h1, hdeg]
  · by_cases h2 : u = PartialInv.otherEnd (hatLink ω y z) (hatLink ω z y) v
    · rw [h2, PartialInv.pairDeg_otherEnd _ _ _ hdeg]
    · rw [PartialInv.pathVerts_interior_deg_two _ _ _ hdeg hu h1 h2]; omega

lemma empty_isSwitchClosed {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) :
    IsSwitchClosed ω y z ∅ :=
  ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩

lemma union_isSwitchClosed {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N)
    {C₁ C₂ : Finset (AugV N q)} (h1 : IsSwitchClosed ω y z C₁) (h2 : IsSwitchClosed ω y z C₂) :
    IsSwitchClosed ω y z (C₁ ∪ C₂) := by
  refine ⟨fun u hu => ?_, fun u hu c u' hs => ?_⟩
  · rcases Finset.mem_union.mp hu with h | h
    · exact h1.1 u h
    · exact h2.1 u h
  · rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_union_left _ (h1.2 u h c u' hs)
    · exact Finset.mem_union_right _ (h2.2 u h c u' hs)

/-- Swap the anchor labels `y ↔ z` on a block `B` if `B` contains exactly one of `y, z` and
    another element `u` of `B` satisfies `inl u ∈ C`. -/
noncomputable def swapBlock {N q : ℕ} (y z : Fin N) (C : Finset (AugV N q))
    (B : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact if ((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C) then
    B.image (Equiv.swap y z)
  else B

lemma swapBlock_involutive {N q : ℕ} (y z : Fin N) (C : Finset (AugV N q)) (B : Finset (Fin N)) :
    swapBlock y z C (swapBlock y z C B) = B := by
  classical
  have himg : ∀ S : Finset (Fin N),
      ((y ∈ S.image (Equiv.swap y z) ∧ z ∉ S.image (Equiv.swap y z)) ∨
       (z ∈ S.image (Equiv.swap y z) ∧ y ∉ S.image (Equiv.swap y z))) ↔
      ((y ∈ S ∧ z ∉ S) ∨ (z ∈ S ∧ y ∉ S)) := by
    intro S
    have hy : y ∈ S.image (Equiv.swap y z) ↔ z ∈ S := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, h⟩
        have : a = z := by simpa using congrArg (Equiv.swap y z) h
        exact this ▸ ha
      · intro hz; exact ⟨z, hz, Equiv.swap_apply_right y z⟩
    have hz : z ∈ S.image (Equiv.swap y z) ↔ y ∈ S := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, h⟩
        have : a = y := by simpa using congrArg (Equiv.swap y z) h
        exact this ▸ ha
      · intro hyS; exact ⟨y, hyS, Equiv.swap_apply_left y z⟩
    rw [hy, hz]; tauto
  have hex : ∀ S : Finset (Fin N),
      (∃ u ∈ S.image (Equiv.swap y z), u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C) ↔
      (∃ u ∈ S, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C) := by
    intro S
    constructor
    · rintro ⟨u, hu, huy, huz, huC⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      have hay : a ≠ y := fun h => huz (by rw [h, Equiv.swap_apply_left])
      have haz : a ≠ z := fun h => huy (by rw [h, Equiv.swap_apply_right])
      rw [Equiv.swap_apply_of_ne_of_ne hay haz] at huC
      exact ⟨a, ha, hay, haz, huC⟩
    · rintro ⟨u, hu, huy, huz, huC⟩
      refine ⟨u, Finset.mem_image.mpr ⟨u, hu, Equiv.swap_apply_of_ne_of_ne huy huz⟩, huy, huz, huC⟩
  unfold swapBlock
  by_cases hc : ((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C)
  · have hc2 : ((y ∈ B.image (Equiv.swap y z) ∧ z ∉ B.image (Equiv.swap y z)) ∨
        (z ∈ B.image (Equiv.swap y z) ∧ y ∉ B.image (Equiv.swap y z))) ∧
        (∃ u ∈ B.image (Equiv.swap y z), u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C) :=
      ⟨(himg B).mpr hc.1, (hex B).mpr hc.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc2), Finset.image_image]
    have hid : (Equiv.swap y z : Fin N → Fin N) ∘ (Equiv.swap y z) = id := by
      funext x; exact Equiv.swap_apply_self y z x
    rw [hid, Finset.image_id]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

lemma block_hatLink_pair {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    {B : Finset (Fin N)} (hBP : B ∈ ω.P.1) (hyB : y ∈ B) (hzB : z ∉ B) :
    ∃ u v : Fin N, u ≠ y ∧ u ≠ z ∧ v ≠ y ∧ v ≠ z ∧ u ≠ v ∧
      B = {y, u, v} ∧ (hatLink ω y z).toFun (Sum.inl u) = some (Sum.inl v) := by
  classical
  have hcard : B.card = 3 := ω.P.2.1.1 B hBP
  have hcard_er : (B.erase y).card = 2 := by rw [Finset.card_erase_of_mem hyB, hcard]
  obtain ⟨u, v, huv, her⟩ := Finset.card_eq_two.mp hcard_er
  have hu_mem : u ∈ B.erase y := by rw [her]; simp
  have hv_mem : v ∈ B.erase y := by rw [her]; simp
  have huy : u ≠ y := (Finset.mem_erase.mp hu_mem).1
  have hvy : v ≠ y := (Finset.mem_erase.mp hv_mem).1
  have huB : u ∈ B := (Finset.mem_erase.mp hu_mem).2
  have hvB : v ∈ B := (Finset.mem_erase.mp hv_mem).2
  have huz : u ≠ z := fun h => hzB (h ▸ huB)
  have hvz : v ≠ z := fun h => hzB (h ▸ hvB)
  have hBeq : B = {y, u, v} := by rw [← Finset.insert_erase hyB, her]
  refine ⟨u, v, huy, huz, hvy, hvz, huv, hBeq, ?_⟩
  unfold hatLink; dsimp only
  have hu_not : ¬(u = y ∨ u = z) := by push Not; exact ⟨huy, huz⟩
  have hord : ∃ w : Fin N, w ≠ y ∧ w ≠ z ∧ ({y, u, w} : Finset (Fin N)) ∈ ω.P.1 :=
    ⟨v, hvy, hvz, hBeq ▸ hBP⟩
  simp only [hu_not, ↓reduceDIte, hord]
  congr 1; congr 1
  have hspec := hord.choose_spec
  have heq := isPartialSTS_unique_block ω.P.2.1 huy.symm hspec.2.2 (by simp) (by simp)
    (hBeq ▸ hBP) (by simp) (by simp)
  have hmem : hord.choose ∈ ({y, u, v} : Finset (Fin N)) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2 | h3
  · exact (hspec.1 h1).elim
  · have hc : ({y, u, hord.choose} : Finset (Fin N)).card = 3 := ω.P.2.1.1 _ hspec.2.2
    rw [h2] at hc
    have hle : ({y, u, u} : Finset (Fin N)).card ≤ 2 := by
      have : ({y, u, u} : Finset (Fin N)) = {y, u} := by ext x; simp
      rw [this]; exact Finset.card_le_two
    omega
  · exact h3

lemma swapBlock_iff_mem_C_y {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    {C : Finset (AugV N q)} (hC : IsSwitchClosed ω y z C)
    {B : Finset (Fin N)} (hBP : B ∈ ω.P.1) {w : Fin N}
    (hyB : y ∈ B) (hzB : z ∉ B) (hwB : w ∈ B) (hwy : w ≠ y) :
    (swapBlock y z C B = B.image (Equiv.swap y z) ∧ Sum.inl w ∈ C) ∨
    (swapBlock y z C B = B ∧ Sum.inl w ∉ C) := by
  classical
  obtain ⟨u, v, huy, huz, hvy, hvz, _, hBeq, hlink⟩ := block_hatLink_pair ω hBP hyB hzB
  have huv_iff : Sum.inl u ∈ C ↔ Sum.inl v ∈ C :=
    ⟨fun hu => hC.2 _ hu true _ hlink,
     fun hv => hC.2 _ hv true _ ((hatLink ω y z).symm _ _ hlink)⟩
  have hw_uv : w = u ∨ w = v := by
    rw [hBeq] at hwB; simp only [Finset.mem_insert, Finset.mem_singleton] at hwB; tauto
  have hw_iff : (∃ a ∈ B, a ≠ y ∧ a ≠ z ∧ Sum.inl a ∈ C) ↔ Sum.inl w ∈ C := by
    constructor
    · rintro ⟨a, haB, hay, _, haC⟩
      rw [hBeq] at haB; simp only [Finset.mem_insert, Finset.mem_singleton] at haB
      rcases haB with rfl | rfl | rfl
      · exact (hay rfl).elim
      · rcases hw_uv with rfl | rfl
        · exact haC
        · exact huv_iff.mp haC
      · rcases hw_uv with rfl | rfl
        · exact huv_iff.mpr haC
        · exact haC
    · intro hwC; exact ⟨w, hwB, hwy, fun h => hzB (h ▸ hwB), hwC⟩
  by_cases hwC : Sum.inl w ∈ C
  · left; refine ⟨?_, hwC⟩; unfold swapBlock; simp [hyB, hzB, hw_iff.mpr hwC]
  · right; refine ⟨?_, hwC⟩; unfold swapBlock
    have hnot : ¬(((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ a ∈ B, a ≠ y ∧ a ≠ z ∧ Sum.inl a ∈ C)) :=
      fun h => hwC (hw_iff.mp h.2)
    simp only [hnot, ↓reduceIte]

lemma swapBlock_iff_mem_C_z {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    {C : Finset (AugV N q)} (hC : IsSwitchClosed ω y z C)
    {B : Finset (Fin N)} (hBP : B ∈ ω.P.1) {w : Fin N}
    (hzB : z ∈ B) (hyB : y ∉ B) (hwB : w ∈ B) (hwz : w ≠ z) :
    (swapBlock y z C B = B.image (Equiv.swap y z) ∧ Sum.inl w ∈ C) ∨
    (swapBlock y z C B = B ∧ Sum.inl w ∉ C) := by
  classical
  obtain ⟨u, v, huz, huy, hvz, hvy, _, hBeq, hlink⟩ := block_hatLink_pair ω hBP hzB hyB
  have huv_iff : Sum.inl u ∈ C ↔ Sum.inl v ∈ C :=
    ⟨fun hu => hC.2 _ hu false _ hlink,
     fun hv => hC.2 _ hv false _ ((hatLink ω z y).symm _ _ hlink)⟩
  have hw_uv : w = u ∨ w = v := by
    rw [hBeq] at hwB; simp only [Finset.mem_insert, Finset.mem_singleton] at hwB; tauto
  have hw_iff : (∃ a ∈ B, a ≠ y ∧ a ≠ z ∧ Sum.inl a ∈ C) ↔ Sum.inl w ∈ C := by
    constructor
    · rintro ⟨a, haB, _, haz, haC⟩
      rw [hBeq] at haB; simp only [Finset.mem_insert, Finset.mem_singleton] at haB
      rcases haB with rfl | rfl | rfl
      · exact (haz rfl).elim
      · rcases hw_uv with rfl | rfl
        · exact haC
        · exact huv_iff.mp haC
      · rcases hw_uv with rfl | rfl
        · exact huv_iff.mpr haC
        · exact haC
    · intro hwC; exact ⟨w, hwB, fun h => hyB (h ▸ hwB), hwz, hwC⟩
  by_cases hwC : Sum.inl w ∈ C
  · left; refine ⟨?_, hwC⟩; unfold swapBlock; simp [hzB, hyB, hw_iff.mpr hwC]
  · right; refine ⟨?_, hwC⟩; unfold swapBlock
    have hnot : ¬(((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ a ∈ B, a ≠ y ∧ a ≠ z ∧ Sum.inl a ∈ C)) :=
      fun h => hwC (hw_iff.mp h.2)
    simp only [hnot, ↓reduceIte]

/-- Core pair-membership characterization for `swapBlock y z C B`. -/
lemma pair_mem_swapBlock_iff {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {C : Finset (AugV N q)} (hC : IsSwitchClosed ω y z C)
    {B : Finset (Fin N)} (hBP : B ∈ ω.P.1) {a b : Fin N} (hab : a ≠ b) :
    (a ∈ swapBlock y z C B ∧ b ∈ swapBlock y z C B) ↔
      ((a ≠ y ∧ a ≠ z ∧ b ≠ y ∧ b ≠ z ∧ a ∈ B ∧ b ∈ B) ∨
       (((a = y ∧ b = z) ∨ (a = z ∧ b = y)) ∧ y ∈ B ∧ z ∈ B) ∨
       (a = y ∧ b ≠ y ∧ b ≠ z ∧
         ((Sum.inl b ∈ C ∧ z ∈ B ∧ y ∉ B ∧ b ∈ B) ∨ (Sum.inl b ∉ C ∧ y ∈ B ∧ b ∈ B))) ∨
       (b = y ∧ a ≠ y ∧ a ≠ z ∧
         ((Sum.inl a ∈ C ∧ z ∈ B ∧ y ∉ B ∧ a ∈ B) ∨ (Sum.inl a ∉ C ∧ y ∈ B ∧ a ∈ B))) ∨
       (a = z ∧ b ≠ y ∧ b ≠ z ∧
         ((Sum.inl b ∈ C ∧ y ∈ B ∧ z ∉ B ∧ b ∈ B) ∨ (Sum.inl b ∉ C ∧ z ∈ B ∧ b ∈ B))) ∨
       (b = z ∧ a ≠ y ∧ a ≠ z ∧
         ((Sum.inl a ∈ C ∧ y ∈ B ∧ z ∉ B ∧ a ∈ B) ∨ (Sum.inl a ∉ C ∧ z ∈ B ∧ a ∈ B)))) := by
  classical
  have hmem_img : ∀ x : Fin N, x ∈ B.image (Equiv.swap y z) ↔ Equiv.swap y z x ∈ B := by
    intro x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, h⟩; rw [← h, Equiv.swap_apply_self]; exact ht
    · intro h; exact ⟨Equiv.swap y z x, h, Equiv.swap_apply_self y z x⟩
  -- Helper for the `y, w` case (`w ∉ {y, z}`)
  have hyw : ∀ w : Fin N, w ≠ y → w ≠ z →
      ((y ∈ swapBlock y z C B ∧ w ∈ swapBlock y z C B) ↔
        ((Sum.inl w ∈ C ∧ z ∈ B ∧ y ∉ B ∧ w ∈ B) ∨ (Sum.inl w ∉ C ∧ y ∈ B ∧ w ∈ B))) := by
    intro w hwy hwz
    have hsw_w : Equiv.swap y z w = w := Equiv.swap_apply_of_ne_of_ne hwy hwz
    by_cases hyzB : y ∈ B ∧ z ∈ B
    · have hno : swapBlock y z C B = B := by
        unfold swapBlock
        have hnot : ¬(((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C)) := by
          rintro ⟨(⟨_, h⟩ | ⟨_, h⟩), _⟩ <;> exact h (by tauto)
        simp only [hnot, ↓reduceIte]
      rw [hno]
      constructor
      · intro ⟨hyB, hwB⟩
        have hBeq : B = {y, z, w} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_contra hxnot
            have h3 : ({y, z, w} : Finset (Fin N)) ⊆ B := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl <;> tauto
            have hcard3 : ({y, z, w} : Finset (Fin N)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hwz.symm]
              simp [hyz, hwy.symm]
            have hsub : insert x ({y, z, w} : Finset (Fin N)) ⊆ B := Finset.insert_subset hx h3
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hxnot, hcard3, ω.P.2.1.1 B hBP] at hle
            omega
          · rw [ω.P.2.1.1 B hBP]; exact Finset.card_le_three
        have hw_notC := isSwitchClosed_not_mem_yz_triple hC hwy hwz (hBeq ▸ hBP)
        exact Or.inr ⟨hw_notC, hyB, hwB⟩
      · rintro (⟨_, _, hy_not, _⟩ | ⟨_, hyB, hwB⟩)
        · exact (hy_not hyzB.1).elim
        · exact ⟨hyB, hwB⟩
    · constructor
      · intro ⟨hyB', hwB'⟩
        by_cases hcond : ((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C)
        · have heq : swapBlock y z C B = B.image (Equiv.swap y z) := by
            unfold swapBlock; simp [hcond]
          rw [heq, hmem_img] at hyB' hwB'
          rw [Equiv.swap_apply_left] at hyB'
          rw [hsw_w] at hwB'
          have hy_not : y ∉ B := fun hyB => hyzB ⟨hyB, hyB'⟩
          rcases swapBlock_iff_mem_C_z ω hC hBP hyB' hy_not hwB' hwz with ⟨_, hwC⟩ | ⟨hno, _⟩
          · exact Or.inl ⟨hwC, hyB', hy_not, hwB'⟩
          · rw [hno] at heq
            have : y ∈ B := by rw [heq]; exact (hmem_img y).mpr (by simpa using hyB')
            exact (hy_not this).elim
        · have heq : swapBlock y z C B = B := by
            unfold swapBlock; simp [hcond]
          rw [heq] at hyB' hwB'
          have hz_not : z ∉ B := fun hzB => hyzB ⟨hyB', hzB⟩
          rcases swapBlock_iff_mem_C_y ω hC hBP hyB' hz_not hwB' hwy with ⟨hsw, hwC⟩ | ⟨_, hw_notC⟩
          · exact (hcond ⟨Or.inl ⟨hyB', hz_not⟩, ⟨w, hwB', hwy, hwz, hwC⟩⟩).elim
          · exact Or.inr ⟨hw_notC, hyB', hwB'⟩
      · rintro (⟨hwC, hzB, hy_not, hwB⟩ | ⟨hw_notC, hyB, hwB⟩)
        · rcases swapBlock_iff_mem_C_z ω hC hBP hzB hy_not hwB hwz with ⟨heq, _⟩ | ⟨_, hno⟩
          · rw [heq, hmem_img, hmem_img, Equiv.swap_apply_left, hsw_w]; exact ⟨hzB, hwB⟩
          · exact (hno hwC).elim
        · have hz_not : z ∉ B := fun hzB => hyzB ⟨hyB, hzB⟩
          rcases swapBlock_iff_mem_C_y ω hC hBP hyB hz_not hwB hwy with ⟨_, hwC⟩ | ⟨heq, _⟩
          · exact (hw_notC hwC).elim
          · rw [heq]; exact ⟨hyB, hwB⟩
  -- Helper for the `z, w` case (`w ∉ {y, z}`)
  have hzw : ∀ w : Fin N, w ≠ y → w ≠ z →
      ((z ∈ swapBlock y z C B ∧ w ∈ swapBlock y z C B) ↔
        ((Sum.inl w ∈ C ∧ y ∈ B ∧ z ∉ B ∧ w ∈ B) ∨ (Sum.inl w ∉ C ∧ z ∈ B ∧ w ∈ B))) := by
    intro w hwy hwz
    have hsw_w : Equiv.swap y z w = w := Equiv.swap_apply_of_ne_of_ne hwy hwz
    by_cases hyzB : y ∈ B ∧ z ∈ B
    · have hno : swapBlock y z C B = B := by
        unfold swapBlock
        have hnot : ¬(((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C)) := by
          rintro ⟨(⟨_, h⟩ | ⟨_, h⟩), _⟩ <;> exact h (by tauto)
        simp only [hnot, ↓reduceIte]
      rw [hno]
      constructor
      · intro ⟨hzB, hwB⟩
        have hBeq : B = {y, z, w} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_contra hxnot
            have h3 : ({y, z, w} : Finset (Fin N)) ⊆ B := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl <;> tauto
            have hcard3 : ({y, z, w} : Finset (Fin N)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hwz.symm]
              simp [hyz, hwy.symm]
            have hle := Finset.card_le_card (Finset.insert_subset hx h3)
            rw [Finset.card_insert_of_notMem hxnot, hcard3, ω.P.2.1.1 B hBP] at hle
            omega
          · rw [ω.P.2.1.1 B hBP]; exact Finset.card_le_three
        have hw_notC := isSwitchClosed_not_mem_yz_triple hC hwy hwz (hBeq ▸ hBP)
        exact Or.inr ⟨hw_notC, hzB, hwB⟩
      · rintro (⟨_, _, hz_not, _⟩ | ⟨_, hzB, hwB⟩)
        · exact (hz_not hyzB.2).elim
        · exact ⟨hzB, hwB⟩
    · constructor
      · intro ⟨hzB', hwB'⟩
        by_cases hcond : ((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C)
        · have heq : swapBlock y z C B = B.image (Equiv.swap y z) := by
            unfold swapBlock; simp [hcond]
          rw [heq, hmem_img] at hzB' hwB'
          rw [Equiv.swap_apply_right] at hzB'
          rw [hsw_w] at hwB'
          have hz_not : z ∉ B := fun hzB => hyzB ⟨hzB', hzB⟩
          rcases swapBlock_iff_mem_C_y ω hC hBP hzB' hz_not hwB' hwy with ⟨_, hwC⟩ | ⟨hno, _⟩
          · exact Or.inl ⟨hwC, hzB', hz_not, hwB'⟩
          · rw [hno] at heq
            have : z ∈ B := by rw [heq]; exact (hmem_img z).mpr (by simpa using hzB')
            exact (hz_not this).elim
        · have heq : swapBlock y z C B = B := by
            unfold swapBlock; simp [hcond]
          rw [heq] at hzB' hwB'
          have hy_not : y ∉ B := fun hyB => hyzB ⟨hyB, hzB'⟩
          rcases swapBlock_iff_mem_C_z ω hC hBP hzB' hy_not hwB' hwz with ⟨_, hwC⟩ | ⟨_, hw_notC⟩
          · exact (hcond ⟨Or.inr ⟨hzB', hy_not⟩, ⟨w, hwB', hwy, hwz, hwC⟩⟩).elim
          · exact Or.inr ⟨hw_notC, hzB', hwB'⟩
      · rintro (⟨hwC, hyB, hz_not, hwB⟩ | ⟨hw_notC, hzB, hwB⟩)
        · rcases swapBlock_iff_mem_C_y ω hC hBP hyB hz_not hwB hwy with ⟨heq, _⟩ | ⟨_, hno⟩
          · rw [heq, hmem_img, hmem_img, Equiv.swap_apply_right, hsw_w]; exact ⟨hyB, hwB⟩
          · exact (hno hwC).elim
        · have hy_not : y ∉ B := fun hyB => hyzB ⟨hyB, hzB⟩
          rcases swapBlock_iff_mem_C_z ω hC hBP hzB hy_not hwB hwz with ⟨_, hwC⟩ | ⟨heq, _⟩
          · exact (hw_notC hwC).elim
          · rw [heq]; exact ⟨hzB, hwB⟩
  -- Case split on `a, b ∈ {y, z}`
  by_cases hay : a = y
  · rcases hay.symm with rfl
    by_cases hbz : b = z
    · rcases hbz.symm with rfl
      have hyz_iff : (y ∈ swapBlock y z C B ∧ z ∈ swapBlock y z C B) ↔ (y ∈ B ∧ z ∈ B) := by
        unfold swapBlock
        split_ifs with hcond
        · rcases hcond.1 with ⟨_, hz⟩ | ⟨_, hy⟩
          · simp [hmem_img, Equiv.swap_apply_left, Equiv.swap_apply_right, hz]
          · simp [hmem_img, Equiv.swap_apply_left, Equiv.swap_apply_right, hy]
        · rfl
      rw [hyz_iff]
      simp [hyz, hyz.symm]
    · have hby : b ≠ y := hab.symm
      rw [hyw b hby hbz]
      simp [hyz, hby, hbz]
  · by_cases haz : a = z
    · rcases haz.symm with rfl
      by_cases hby : b = y
      · rcases hby.symm with rfl
        have hyz_iff : (z ∈ swapBlock y z C B ∧ y ∈ swapBlock y z C B) ↔ (y ∈ B ∧ z ∈ B) := by
          unfold swapBlock
          split_ifs with hcond
          · rcases hcond.1 with ⟨_, hz⟩ | ⟨_, hy⟩
            · simp [hmem_img, Equiv.swap_apply_left, Equiv.swap_apply_right, hz]
            · simp [hmem_img, Equiv.swap_apply_left, Equiv.swap_apply_right, hy]
          · tauto
        rw [hyz_iff]
        simp [hyz, hyz.symm]
      · have hbz : b ≠ z := hab.symm
        rw [hzw b hby hbz]
        simp [hyz.symm, hby, hbz]
    · by_cases hby : b = y
      · rcases hby.symm with rfl
        rw [and_comm, hyw a hay haz]
        simp [hay, haz, hyz]
      · by_cases hbz : b = z
        · rcases hbz.symm with rfl
          rw [and_comm, hzw a hay haz]
          simp [hay, haz, hyz.symm]
        · have hne : (a ∈ swapBlock y z C B ∧ b ∈ swapBlock y z C B) ↔ (a ∈ B ∧ b ∈ B) := by
            unfold swapBlock
            split_ifs
            · rw [hmem_img, hmem_img, Equiv.swap_apply_of_ne_of_ne hay haz,
                  Equiv.swap_apply_of_ne_of_ne hby hbz]
            · rfl
          rw [hne]
          simp [hay, haz, hby, hbz]

/-- Lemma A.1(iv): Swapping `y ↔ z` along any switch-closed set `C` produces a valid
    `ColoredPacking N i q`. -/
noncomputable def swapComponent {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) :
    ColoredPacking N i q := by
  classical
  let P' : Finset (Finset (Fin N)) := ω.P.1.image (swapBlock y z C)
  have hcard3 : ∀ B' ∈ P', B'.card = 3 := by
    intro B' hB'
    obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
    unfold swapBlock
    split_ifs
    · rw [Finset.card_image_of_injective _ (Equiv.swap y z).injective]; exact ω.P.2.1.1 B hBP
    · exact ω.P.2.1.1 B hBP
  have huniq : ∀ u v : Fin N, u ≠ v → ∀ B₁ ∈ ω.P.1, ∀ B₂ ∈ ω.P.1,
      u ∈ swapBlock y z C B₁ → v ∈ swapBlock y z C B₁ →
      u ∈ swapBlock y z C B₂ → v ∈ swapBlock y z C B₂ → B₁ = B₂ := by
    intro u v huv B₁ hB₁ B₂ hB₂ hu1 hv1 hu2 hv2
    have h1 := (pair_mem_swapBlock_iff ω hyz hC hB₁ huv).mp ⟨hu1, hv1⟩
    have h2 := (pair_mem_swapBlock_iff ω hyz hC hB₂ huv).mp ⟨hu2, hv2⟩
    rcases h1 with ⟨hu1y, hu1z, hv1y, hv1z, huB1, hvB1⟩ | ⟨hyz1, hyB1, hzB1⟩ |
      ⟨rfl, hvy, hvz, hcase1⟩ | ⟨rfl, huy, huz, hcase1⟩ |
      ⟨rfl, hvy, hvz, hcase1⟩ | ⟨rfl, huy, huz, hcase1⟩
    · rcases h2 with ⟨_, _, _, _, huB2, hvB2⟩ | _ | _ | _ | _ | _
      · exact isPartialSTS_unique_block ω.P.2.1 huv hB₁ huB1 hvB1 hB₂ huB2 hvB2
      all_goals omega
    · rcases h2 with _ | ⟨_, hyB2, hzB2⟩ | _ | _ | _ | _
      · exfalso; rcases hyz1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      · exact isPartialSTS_unique_block ω.P.2.1 hyz hB₁ hyB1 hzB1 hB₂ hyB2 hzB2
      all_goals (exfalso; rcases hyz1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
    · rcases h2 with _ | _ | ⟨_, _, _, hcase2⟩ | _ | _ | _
      · exfalso; tauto
      · exfalso; tauto
      · rcases hcase1 with ⟨hvC, hzB1, _, hvB1⟩ | ⟨hv_notC, hyB1, hvB1⟩
        · rcases hcase2 with ⟨_, hzB2, _, hvB2⟩ | ⟨hno, _, _⟩
          · exact isPartialSTS_unique_block ω.P.2.1 hvz.symm hB₁ hzB1 hvB1 hB₂ hzB2 hvB2
          · exact (hno hvC).elim
        · rcases hcase2 with ⟨hvC, _, _, _⟩ | ⟨_, hyB2, hvB2⟩
          · exact (hv_notC hvC).elim
          · exact isPartialSTS_unique_block ω.P.2.1 hvy.symm hB₁ hyB1 hvB1 hB₂ hyB2 hvB2
      all_goals (exfalso; tauto)
    · rcases h2 with _ | _ | _ | ⟨_, _, _, hcase2⟩ | _ | _
      · exfalso; tauto
      · exfalso; tauto
      · exfalso; tauto
      · rcases hcase1 with ⟨huC, hzB1, _, huB1⟩ | ⟨hu_notC, hyB1, huB1⟩
        · rcases hcase2 with ⟨_, hzB2, _, huB2⟩ | ⟨hno, _, _⟩
          · exact isPartialSTS_unique_block ω.P.2.1 huz.symm hB₁ hzB1 huB1 hB₂ hzB2 huB2
          · exact (hno huC).elim
        · rcases hcase2 with ⟨huC, _, _, _⟩ | ⟨_, hyB2, huB2⟩
          · exact (hu_notC huC).elim
          · exact isPartialSTS_unique_block ω.P.2.1 huy.symm hB₁ hyB1 huB1 hB₂ hyB2 huB2
      all_goals (exfalso; tauto)
    · rcases h2 with _ | _ | _ | _ | ⟨_, _, _, hcase2⟩ | _
      · exfalso; tauto
      · exfalso; tauto
      · exfalso; tauto
      · exfalso; tauto
      · rcases hcase1 with ⟨hvC, hyB1, _, hvB1⟩ | ⟨hv_notC, hzB1, hvB1⟩
        · rcases hcase2 with ⟨_, hyB2, _, hvB2⟩ | ⟨hno, _, _⟩
          · exact isPartialSTS_unique_block ω.P.2.1 hvy.symm hB₁ hyB1 hvB1 hB₂ hyB2 hvB2
          · exact (hno hvC).elim
        · rcases hcase2 with ⟨hvC, _, _, _⟩ | ⟨_, hzB2, hvB2⟩
          · exact (hv_notC hvC).elim
          · exact isPartialSTS_unique_block ω.P.2.1 hvz.symm hB₁ hzB1 hvB1 hB₂ hzB2 hvB2
      · exfalso; tauto
    · rcases h2 with _ | _ | _ | _ | _ | ⟨_, _, _, hcase2⟩
      · exfalso; tauto
      · exfalso; tauto
      · exfalso; tauto
      · exfalso; tauto
      · exfalso; tauto
      · rcases hcase1 with ⟨huC, hyB1, _, huB1⟩ | ⟨hu_notC, hzB1, huB1⟩
        · rcases hcase2 with ⟨_, hyB2, _, huB2⟩ | ⟨hno, _, _⟩
          · exact isPartialSTS_unique_block ω.P.2.1 huy.symm hB₁ hyB1 huB1 hB₂ hyB2 huB2
          · exact (hno huC).elim
        · rcases hcase2 with ⟨huC, _, _, _⟩ | ⟨_, hzB2, huB2⟩
          · exact (hu_notC huC).elim
          · exact isPartialSTS_unique_block ω.P.2.1 huz.symm hB₁ hzB1 huB1 hB₂ hzB2 huB2
  have hP'_sts : IsPartialSTS N P' := by
    refine ⟨hcard3, fun u v huv => ?_⟩
    unfold pairBlockCount
    rw [Finset.card_le_one]
    intro B₁' h1 B₂' h2
    rcases Finset.mem_filter.mp h1 with ⟨hB₁'P, hu1, hv1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hB₂'P, hu2, hv2⟩
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hB₁'P
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hB₂'P
    exact congrArg (swapBlock y z C) (huniq u v huv B₁ hB₁ B₂ hB₂ hu1 hv1 hu2 hv2)
  have hP'_card : P'.card = i := by
    rw [Finset.card_image_of_injOn, ω.P.2.2]
    intro B₁ hB₁ B₂ hB₂ heq
    have hcard : (swapBlock y z C B₁).card = 3 := hcard3 _ (Finset.mem_image_of_mem _ hB₁)
    obtain ⟨u, v, huv, _⟩ : ∃ u v, u ≠ v ∧ u ∈ swapBlock y z C B₁ ∧ v ∈ swapBlock y z C B₁ := by
      have hgt : 1 < (swapBlock y z C B₁).card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      exact ⟨u, v, huv, hu, hv⟩
    exact huniq u v huv B₁ hB₁ B₂ hB₂ (by tauto) (by tauto)
      (heq ▸ (by tauto)) (heq ▸ (by tauto))
  -- Swapped matchings `M' t`: conjugate by `Equiv.swap y z` iff `inr t ∈ C`.
  let mate' : Fin q → Fin N → Fin N := fun t x =>
    if Sum.inr t ∈ C then Equiv.swap y z ((ω.M t).mate (Equiv.swap y z x)) else (ω.M t).mate x
  -- Key helper: `inr t ∈ C ↔ inl ((ω.M t).mate y) ∈ C` and `↔ inl ((ω.M t).mate z) ∈ C` when `(ω.M t).mate y ≠ z`.
  have ht_y_iff : ∀ t : Fin q, (ω.M t).mate y ≠ z →
      (Sum.inr t ∈ C ↔ Sum.inl ((ω.M t).mate y) ∈ C) := by
    intro t hne
    have hlink : (hatLink ω y z).toFun (Sum.inr t) = some (Sum.inl ((ω.M t).mate y)) := by
      unfold hatLink; simp [hne]
    exact ⟨fun htC => hC.2 _ htC true _ hlink,
           fun huC => hC.2 _ huC true _ ((hatLink ω y z).symm _ _ hlink)⟩
  have ht_z_iff : ∀ t : Fin q, (ω.M t).mate y ≠ z →
      (Sum.inr t ∈ C ↔ Sum.inl ((ω.M t).mate z) ∈ C) := by
    intro t hne
    have hne' : (ω.M t).mate z ≠ y := fun h => hne (by rw [← h, (ω.M t).involutive])
    have hlink : (hatLink ω z y).toFun (Sum.inr t) = some (Sum.inl ((ω.M t).mate z)) := by
      unfold hatLink; simp [hne']
    exact ⟨fun htC => hC.2 _ htC false _ hlink,
           fun huC => hC.2 _ huC false _ ((hatLink ω z y).symm _ _ hlink)⟩
  -- For any `t : Fin q` and `a : Fin N`, `(leaveGraph N P').Adj a (mate' t a)`.
  have hM'_adj : ∀ t : Fin q, ∀ a : Fin N, (leaveGraph N P').Adj a (mate' t a) := by
    intro t a
    have hinv : ∀ x, mate' t (mate' t x) = x := fun x => by
      dsimp only [mate']
      split_ifs
      · simp [(ω.M t).involutive]
      · exact (ω.M t).involutive x
    have hne_self : a ≠ mate' t a := by
      dsimp only [mate']
      split_ifs
      · intro h
        have := congrArg (Equiv.swap y z) h
        simp only [Equiv.swap_apply_self] at this
        exact (ω.M t).ne_self (Equiv.swap y z a) this.symm
      · exact ((ω.M t).ne_self a).symm
    refine ⟨hne_self, ?_⟩
    intro B' hB'P ⟨haB', hmb'⟩
    obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'P
    have hpair := (pair_mem_swapBlock_iff ω hyz hC hBP hne_self).mp ⟨haB', hmb'⟩
    -- Notice: if `inr t ∈ C`, then `(ω.M t).mate y ≠ z`.
    have htz_of_C : Sum.inr t ∈ C → (ω.M t).mate y ≠ z := fun htC h =>
      isSwitchClosed_not_mem_yz_color hyz hC h htC
    dsimp only [mate'] at hpair hne_self
    by_cases htC : Sum.inr t ∈ C
    · simp only [htC, ↓reduceIte] at hpair hne_self
      have htz := htz_of_C htC
      have htz' : (ω.M t).mate z ≠ y := fun h => htz (by rw [← h, (ω.M t).involutive])
      rcases hpair with ⟨hay, haz, hmy, hmz, haB, hmB⟩ | ⟨hyz1, hyB, hzB⟩ |
        ⟨hay, hmy, hmz, hcase⟩ | ⟨hmy_eq, hay, haz, hcase⟩ |
        ⟨haz, hmy, hmz, hcase⟩ | ⟨hmz_eq, hay, haz, hcase⟩
      · have hsw_a : Equiv.swap y z a = a := Equiv.swap_apply_of_ne_of_ne hay haz
        rw [hsw_a] at hmB hmy hmz
        have hma_y : (ω.M t).mate a ≠ y := fun h => hmz (by rw [h, Equiv.swap_apply_left])
        have hma_z : (ω.M t).mate a ≠ z := fun h => hmy (by rw [h, Equiv.swap_apply_right])
        rw [Equiv.swap_apply_of_ne_of_ne hma_y hma_z] at hmB
        exact ((ω.M t).adj a).2 B hBP ⟨haB, hmB⟩
      · rcases hyz1 with ⟨hay, hmz⟩ | ⟨haz, hmy⟩
        · rw [hay, Equiv.swap_apply_left] at hmz
          have h1 : (ω.M t).mate z = y := by
            have := congrArg (Equiv.swap y z) hmz; simpa using this
          exact htz' h1
        · rw [haz, Equiv.swap_apply_right] at hmy
          have h1 : (ω.M t).mate y = z := by
            have := congrArg (Equiv.swap y z) hmy; simpa using this
          exact htz h1
      · rw [hay, Equiv.swap_apply_left] at hmy hmz hcase
        have hmzy : (ω.M t).mate z ≠ y := htz'
        have hmzz : (ω.M t).mate z ≠ z := (ω.M t).ne_self z
        rw [Equiv.swap_apply_of_ne_of_ne hmzy hmzz] at hcase
        rcases hcase with ⟨_, hzB, _, hmB⟩ | ⟨hno, _, _⟩
        · exact ((ω.M t).adj z).2 B hBP ⟨hzB, hmB⟩
        · exact hno ((ht_z_iff t htz).mp htC)
      · have hsw_a : Equiv.swap y z a = a := Equiv.swap_apply_of_ne_of_ne hay haz
        rw [hsw_a] at hmy_eq
        have hma_z : (ω.M t).mate a = z := by
          have := congrArg (Equiv.swap y z) hmy_eq; simpa using this
        have ha_eq : a = (ω.M t).mate z := by rw [← hma_z, (ω.M t).involutive]
        rcases hcase with ⟨_, hzB, _, haB⟩ | ⟨hno, _, _⟩
        · exact ((ω.M t).adj a).2 B hBP ⟨haB, hma_z ▸ hzB⟩
        · exact hno (ha_eq ▸ (ht_z_iff t htz).mp htC)
      · rw [haz, Equiv.swap_apply_right] at hmy hmz hcase
        have hmyy : (ω.M t).mate y ≠ y := (ω.M t).ne_self y
        rw [Equiv.swap_apply_of_ne_of_ne hmyy htz] at hcase
        rcases hcase with ⟨_, hyB, _, hmB⟩ | ⟨hno, _, _⟩
        · exact ((ω.M t).adj y).2 B hBP ⟨hyB, hmB⟩
        · exact hno ((ht_y_iff t htz).mp htC)
      · have hsw_a : Equiv.swap y z a = a := Equiv.swap_apply_of_ne_of_ne hay haz
        rw [hsw_a] at hmz_eq
        have hma_y : (ω.M t).mate a = y := by
          have := congrArg (Equiv.swap y z) hmz_eq; simpa using this
        have ha_eq : a = (ω.M t).mate y := by rw [← hma_y, (ω.M t).involutive]
        rcases hcase with ⟨_, hyB, _, haB⟩ | ⟨hno, _, _⟩
        · exact ((ω.M t).adj a).2 B hBP ⟨haB, hma_y ▸ hyB⟩
        · exact hno (ha_eq ▸ (ht_y_iff t htz).mp htC)
    · simp only [htC, ↓reduceIte] at hpair hne_self
      rcases hpair with ⟨_, _, _, _, haB, hmB⟩ | ⟨hyz1, hyB, hzB⟩ |
        ⟨hay, hmy, hmz, hcase⟩ | ⟨hmy_eq, hay, haz, hcase⟩ |
        ⟨haz, hmy, hmz, hcase⟩ | ⟨hmz_eq, hay, haz, hcase⟩
      · exact ((ω.M t).adj a).2 B hBP ⟨haB, hmB⟩
      · rcases hyz1 with ⟨hay, hmz⟩ | ⟨haz, hmy⟩
        · rw [hay] at hmz; exact ((ω.M t).adj y).2 B hBP ⟨hyB, hmz ▸ hzB⟩
        · rw [haz] at hmy; exact ((ω.M t).adj z).2 B hBP ⟨hzB, hmy ▸ hyB⟩
      · rw [hay] at hmy hmz hcase
        rcases hcase with ⟨hmC, _, _, _⟩ | ⟨_, hyB, hmB⟩
        · exact htC ((ht_y_iff t hmz).mpr hmC)
        · exact ((ω.M t).adj y).2 B hBP ⟨hyB, hmB⟩
      · have ha_eq : a = (ω.M t).mate y := by rw [← hmy_eq, (ω.M t).involutive]
        rcases hcase with ⟨haC, _, _, _⟩ | ⟨_, hyB, haB⟩
        · exact htC ((ht_y_iff t (ha_eq ▸ haz)).mpr (ha_eq ▸ haC))
        · exact ((ω.M t).adj a).2 B hBP ⟨haB, hmy_eq ▸ hyB⟩
      · rw [haz] at hmy hmz hcase
        have htz : (ω.M t).mate y ≠ z := fun h => hmy (by rw [← h, (ω.M t).involutive])
        rcases hcase with ⟨hmC, _, _, _⟩ | ⟨_, hzB, hmB⟩
        · exact htC ((ht_z_iff t htz).mpr hmC)
        · exact ((ω.M t).adj z).2 B hBP ⟨hzB, hmB⟩
      · have ha_eq : a = (ω.M t).mate z := by rw [← hmz_eq, (ω.M t).involutive]
        have htz : (ω.M t).mate y ≠ z := fun h => hay (by rw [ha_eq, ← h, (ω.M t).involutive])
        rcases hcase with ⟨haC, _, _, _⟩ | ⟨_, hzB, haB⟩
        · exact htC ((ht_z_iff t htz).mpr (ha_eq ▸ haC))
        · exact ((ω.M t).adj a).2 B hBP ⟨haB, hmz_eq ▸ hzB⟩
  let M' : Fin q → PerfectMatching (leaveGraph N P') := fun t =>
    { mate := mate' t
      involutive := fun x => by
        dsimp only [mate']; split_ifs
        · simp [(ω.M t).involutive]
        · exact (ω.M t).involutive x
      adj := hM'_adj t }
  have hdisj' : IsDisjointPmTuple (leaveGraph N P') q M' := by
    intro t₁ t₂ hne a heq
    dsimp only [M', mate'] at heq
    by_cases h1 : Sum.inr t₁ ∈ C <;> by_cases h2 : Sum.inr t₂ ∈ C
    · simp only [h1, h2, ↓reduceIte] at heq
      have := congrArg (Equiv.swap y z) heq
      simp only [Equiv.swap_apply_self] at this
      exact ω.disj t₁ t₂ hne (Equiv.swap y z a) this
    · simp only [h1, h2, ↓reduceIte] at heq
      have htz1 : (ω.M t₁).mate y ≠ z := fun h => isSwitchClosed_not_mem_yz_color hyz hC h h1
      have htz1' : (ω.M t₁).mate z ≠ y := fun h => htz1 (by rw [← h, (ω.M t₁).involutive])
      by_cases hay : a = y
      · rcases hay.symm with rfl
        rw [Equiv.swap_apply_left] at heq
        have hsw : Equiv.swap y z ((ω.M t₁).mate z) = (ω.M t₁).mate z :=
          Equiv.swap_apply_of_ne_of_ne htz1' ((ω.M t₁).ne_self z)
        rw [hsw] at heq
        have huC : Sum.inl ((ω.M t₁).mate z) ∈ C := (ht_z_iff t₁ htz1).mp h1
        rw [heq] at huC
        have htz2 : (ω.M t₂).mate y ≠ z := by rw [← heq]; exact (ω.M t₁).ne_self z
        exact h2 ((ht_y_iff t₂ htz2).mpr huC)
      · by_cases haz : a = z
        · rcases haz.symm with rfl
          rw [Equiv.swap_apply_right] at heq
          have hsw : Equiv.swap y z ((ω.M t₁).mate y) = (ω.M t₁).mate y :=
            Equiv.swap_apply_of_ne_of_ne ((ω.M t₁).ne_self y) htz1
          rw [hsw] at heq
          have huC : Sum.inl ((ω.M t₁).mate y) ∈ C := (ht_y_iff t₁ htz1).mp h1
          rw [heq] at huC
          have htz2 : (ω.M t₂).mate y ≠ z := fun h =>
            ((ω.M t₁).ne_self y) (by rw [heq, ← h, (ω.M t₂).involutive])
          exact h2 ((ht_z_iff t₂ htz2).mpr huC)
        · rw [Equiv.swap_apply_of_ne_of_ne hay haz] at heq
          by_cases hm1y : (ω.M t₁).mate a = y
          · rw [hm1y, Equiv.swap_apply_left] at heq
            have ha_eq : a = (ω.M t₁).mate y := by rw [← hm1y, (ω.M t₁).involutive]
            have haC : Sum.inl a ∈ C := ha_eq ▸ (ht_y_iff t₁ htz1).mp h1
            have ha_eq2 : a = (ω.M t₂).mate z := by rw [heq, (ω.M t₂).involutive]
            have htz2 : (ω.M t₂).mate y ≠ z := fun h =>
              hay (by rw [ha_eq2, ← h, (ω.M t₂).involutive])
            exact h2 ((ht_z_iff t₂ htz2).mpr (ha_eq2 ▸ haC))
          · by_cases hm1z : (ω.M t₁).mate a = z
            · rw [hm1z, Equiv.swap_apply_right] at heq
              have ha_eq : a = (ω.M t₁).mate z := by rw [← hm1z, (ω.M t₁).involutive]
              have haC : Sum.inl a ∈ C := ha_eq ▸ (ht_z_iff t₁ htz1).mp h1
              have ha_eq2 : a = (ω.M t₂).mate y := by rw [heq, (ω.M t₂).involutive]
              exact h2 ((ht_y_iff t₂ (ha_eq2 ▸ haz)).mpr (ha_eq2 ▸ haC))
            · rw [Equiv.swap_apply_of_ne_of_ne hm1y hm1z] at heq
              exact ω.disj t₁ t₂ hne a heq
    · simp only [h1, h2, ↓reduceIte] at heq
      have htz2 : (ω.M t₂).mate y ≠ z := fun h => isSwitchClosed_not_mem_yz_color hyz hC h h2
      have htz2' : (ω.M t₂).mate z ≠ y := fun h => htz2 (by rw [← h, (ω.M t₂).involutive])
      by_cases hay : a = y
      · rcases hay.symm with rfl
        rw [Equiv.swap_apply_left] at heq
        have hsw : Equiv.swap y z ((ω.M t₂).mate z) = (ω.M t₂).mate z :=
          Equiv.swap_apply_of_ne_of_ne htz2' ((ω.M t₂).ne_self z)
        rw [hsw] at heq
        have huC : Sum.inl ((ω.M t₂).mate z) ∈ C := (ht_z_iff t₂ htz2).mp h2
        rw [← heq] at huC
        have htz1 : (ω.M t₁).mate y ≠ z := by rw [heq]; exact (ω.M t₂).ne_self z
        exact h1 ((ht_y_iff t₁ htz1).mpr huC)
      · by_cases haz : a = z
        · rcases haz.symm with rfl
          rw [Equiv.swap_apply_right] at heq
          have hsw : Equiv.swap y z ((ω.M t₂).mate y) = (ω.M t₂).mate y :=
            Equiv.swap_apply_of_ne_of_ne ((ω.M t₂).ne_self y) htz2
          rw [hsw] at heq
          have huC : Sum.inl ((ω.M t₂).mate y) ∈ C := (ht_y_iff t₂ htz2).mp h2
          rw [← heq] at huC
          have htz1 : (ω.M t₁).mate y ≠ z := fun h =>
            ((ω.M t₂).ne_self y) (by rw [← heq, ← h, (ω.M t₁).involutive])
          exact h1 ((ht_z_iff t₁ htz1).mpr huC)
        · rw [Equiv.swap_apply_of_ne_of_ne hay haz] at heq
          by_cases hm2y : (ω.M t₂).mate a = y
          · rw [hm2y, Equiv.swap_apply_left] at heq
            have ha_eq : a = (ω.M t₂).mate y := by rw [← hm2y, (ω.M t₂).involutive]
            have haC : Sum.inl a ∈ C := ha_eq ▸ (ht_y_iff t₂ htz2).mp h2
            have ha_eq1 : a = (ω.M t₁).mate z := by rw [← heq, (ω.M t₁).involutive]
            have htz1 : (ω.M t₁).mate y ≠ z := fun h =>
              hay (by rw [ha_eq1, ← h, (ω.M t₁).involutive])
            exact h1 ((ht_z_iff t₁ htz1).mpr (ha_eq1 ▸ haC))
          · by_cases hm2z : (ω.M t₂).mate a = z
            · rw [hm2z, Equiv.swap_apply_right] at heq
              have ha_eq : a = (ω.M t₂).mate z := by rw [← hm2z, (ω.M t₂).involutive]
              have haC : Sum.inl a ∈ C := ha_eq ▸ (ht_z_iff t₂ htz2).mp h2
              have ha_eq1 : a = (ω.M t₁).mate y := by rw [← heq, (ω.M t₁).involutive]
              exact h1 ((ht_y_iff t₁ (ha_eq1 ▸ haz)).mpr (ha_eq1 ▸ haC))
            · rw [Equiv.swap_apply_of_ne_of_ne hm2y hm2z] at heq
              exact ω.disj t₁ t₂ hne a heq
    · simp only [h1, h2, ↓reduceIte] at heq
      exact ω.disj t₁ t₂ hne a heq
  exact ⟨⟨P', hP'_sts, hP'_card⟩, M', hdisj'⟩

/-- Exact leave adjacency transformation under `swapComponent`. -/
theorem swapComponent_leaveAdj_iff {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) (a b : Fin N) :
    let ω' := swapComponent ω hyz C hC
    (coloredLeaveGraph ω').Adj a b ↔
      if a = y ∧ b ≠ y ∧ b ≠ z then
        if Sum.inl b ∈ C then (coloredLeaveGraph ω).Adj z b else (coloredLeaveGraph ω).Adj y b
      else if b = y ∧ a ≠ y ∧ a ≠ z then
        if Sum.inl a ∈ C then (coloredLeaveGraph ω).Adj z a else (coloredLeaveGraph ω).Adj y a
      else if a = z ∧ b ≠ y ∧ b ≠ z then
        if Sum.inl b ∈ C then (coloredLeaveGraph ω).Adj y b else (coloredLeaveGraph ω).Adj z b
      else if b = z ∧ a ≠ y ∧ a ≠ z then
        if Sum.inl a ∈ C then (coloredLeaveGraph ω).Adj y a else (coloredLeaveGraph ω).Adj z a
      else (coloredLeaveGraph ω).Adj a b := by
  classical
  intro ω'
  -- Auxiliary: `leaveGraph N ω'.P.1` and `ω'.M t` transformation for a pair `(a, b)`
  have ht_y_iff : ∀ t : Fin q, (ω.M t).mate y ≠ z →
      (Sum.inr t ∈ C ↔ Sum.inl ((ω.M t).mate y) ∈ C) := by
    intro t hne
    have hlink : (hatLink ω y z).toFun (Sum.inr t) = some (Sum.inl ((ω.M t).mate y)) := by
      unfold hatLink; simp [hne]
    exact ⟨fun htC => hC.2 _ htC true _ hlink,
           fun huC => hC.2 _ huC true _ ((hatLink ω y z).symm _ _ hlink)⟩
  have ht_z_iff : ∀ t : Fin q, (ω.M t).mate y ≠ z →
      (Sum.inr t ∈ C ↔ Sum.inl ((ω.M t).mate z) ∈ C) := by
    intro t hne
    have hne' : (ω.M t).mate z ≠ y := fun h => hne (by rw [← h, (ω.M t).involutive])
    have hlink : (hatLink ω z y).toFun (Sum.inr t) = some (Sum.inl ((ω.M t).mate z)) := by
      unfold hatLink; simp [hne']
    exact ⟨fun htC => hC.2 _ htC false _ hlink,
           fun huC => hC.2 _ huC false _ ((hatLink ω z y).symm _ _ hlink)⟩
  have hhelper_yw : ∀ w : Fin N, w ≠ y → w ≠ z →
      ((coloredLeaveGraph ω').Adj y w ↔
        if Sum.inl w ∈ C then (coloredLeaveGraph ω).Adj z w else (coloredLeaveGraph ω).Adj y w) := by
    intro w hwy hwz
    have hP'_iff : (∃ B' ∈ ω'.P.1, y ∈ B' ∧ w ∈ B') ↔
        (if Sum.inl w ∈ C then ∃ B ∈ ω.P.1, z ∈ B ∧ w ∈ B else ∃ B ∈ ω.P.1, y ∈ B ∧ w ∈ B) := by
      simp only [ω', swapComponent, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨B, hBP, rfl⟩, hyB', hwB'⟩
        have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hwy.symm).mp ⟨hyB', hwB'⟩
        simp [hyz, hwy, hwz] at hp
        rcases hp with ⟨hwC, hzB, _, hwB⟩ | ⟨hw_notC, hyB, hwB⟩
        · simp only [hwC, ↓reduceIte]; exact ⟨B, hBP, hzB, hwB⟩
        · simp only [hw_notC, ↓reduceIte]; exact ⟨B, hBP, hyB, hwB⟩
      · split_ifs with hwC
        · rintro ⟨B, hBP, hzB, hwB⟩
          have hy_not : y ∉ B := by
            intro hyB
            have hBeq : B = {y, z, w} := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                by_contra hxnot
                have h3 : ({y, z, w} : Finset (Fin N)) ⊆ B := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl <;> tauto
                have hcard3 : ({y, z, w} : Finset (Fin N)).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hwz.symm]
                  simp [hyz, hwy.symm]
                have hle := Finset.card_le_card (Finset.insert_subset hx h3)
                rw [Finset.card_insert_of_notMem hxnot, hcard3, ω.P.2.1.1 B hBP] at hle
                omega
              · rw [ω.P.2.1.1 B hBP]; exact Finset.card_le_three
            exact isSwitchClosed_not_mem_yz_triple hC hwy hwz (hBeq ▸ hBP) hwC
          have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hwy.symm).mpr
            (Or.inr (Or.inr (Or.inl ⟨rfl, hwy, hwz, Or.inl ⟨hwC, hzB, hy_not, hwB⟩⟩)))
          exact ⟨swapBlock y z C B, ⟨B, hBP, rfl⟩, hp⟩
        · rintro ⟨B, hBP, hyB, hwB⟩
          have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hwy.symm).mpr
            (Or.inr (Or.inr (Or.inl ⟨rfl, hwy, hwz, Or.inr ⟨hwC, hyB, hwB⟩⟩)))
          exact ⟨swapBlock y z C B, ⟨B, hBP, rfl⟩, hp⟩
    have hM'_iff : (∃ t : Fin q, (ω'.M t).mate y = w) ↔
        (if Sum.inl w ∈ C then ∃ t : Fin q, (ω.M t).mate z = w else ∃ t : Fin q, (ω.M t).mate y = w) := by
      simp only [ω', swapComponent]
      constructor
      · rintro ⟨t, ht⟩
        by_cases htC : Sum.inr t ∈ C
        · simp only [htC, ↓reduceIte, Equiv.swap_apply_left] at ht
          have htz : (ω.M t).mate y ≠ z := fun h => isSwitchClosed_not_mem_yz_color hyz hC h htC
          have htz' : (ω.M t).mate z ≠ y := fun h => htz (by rw [← h, (ω.M t).involutive])
          rw [Equiv.swap_apply_of_ne_of_ne htz' ((ω.M t).ne_self z)] at ht
          have hwC : Sum.inl w ∈ C := ht ▸ (ht_z_iff t htz).mp htC
          simp only [hwC, ↓reduceIte]; exact ⟨t, ht⟩
        · simp only [htC, ↓reduceIte] at ht
          have hw_notC : Sum.inl w ∉ C := fun hwC => htC ((ht_y_iff t (ht.symm ▸ hwz)).mpr (ht ▸ hwC))
          simp only [hw_notC, ↓reduceIte]; exact ⟨t, ht⟩
      · split_ifs with hwC
        · rintro ⟨t, ht⟩
          have htz : (ω.M t).mate y ≠ z := fun h => hwy (by rw [← ht, ← h, (ω.M t).involutive])
          have htC : Sum.inr t ∈ C := (ht_z_iff t htz).mpr (ht.symm ▸ hwC)
          refine ⟨t, ?_⟩
          simp only [htC, ↓reduceIte, Equiv.swap_apply_left, ht]
          exact Equiv.swap_apply_of_ne_of_ne hwy hwz
        · rintro ⟨t, ht⟩
          have ht_notC : Sum.inr t ∉ C := fun htC => hwC (ht ▸ (ht_y_iff t (ht.symm ▸ hwz)).mp htC)
          exact ⟨t, by simp [ht_notC, ht]⟩
    unfold coloredLeaveGraph leaveGraph
    dsimp only
    split_ifs at hP'_iff hM'_iff ⊢ with hwC
    · constructor
      · intro ⟨⟨_, hnoB⟩, hnoM⟩
        refine ⟨⟨hwz.symm, fun B hBP hmem => ?_⟩, fun t ht => hnoM t ?_⟩
        · obtain ⟨B', hB', hmem'⟩ := hP'_iff.mpr ⟨B, hBP, hmem⟩
          exact hnoB B' hB' hmem'
        · exfalso; obtain ⟨t', ht'⟩ := hM'_iff.mpr ⟨t, ht⟩; exact hnoM t' ht'
      · intro ⟨⟨_, hnoB⟩, hnoM⟩
        refine ⟨⟨hwy.symm, fun B' hB' hmem' => ?_⟩, fun t ht => ?_⟩
        · obtain ⟨B, hBP, hmem⟩ := hP'_iff.mp ⟨B', hB', hmem'⟩
          exact hnoB B hBP hmem
        · obtain ⟨t', ht'⟩ := hM'_iff.mp ⟨t, ht⟩
          exact hnoM t' ht'
    · constructor
      · intro ⟨⟨_, hnoB⟩, hnoM⟩
        refine ⟨⟨hwy.symm, fun B hBP hmem => ?_⟩, fun t ht => ?_⟩
        · obtain ⟨B', hB', hmem'⟩ := hP'_iff.mpr ⟨B, hBP, hmem⟩
          exact hnoB B' hB' hmem'
        · obtain ⟨t', ht'⟩ := hM'_iff.mpr ⟨t, ht⟩
          exact hnoM t' ht'
      · intro ⟨⟨_, hnoB⟩, hnoM⟩
        refine ⟨⟨hwy.symm, fun B' hB' hmem' => ?_⟩, fun t ht => ?_⟩
        · obtain ⟨B, hBP, hmem⟩ := hP'_iff.mp ⟨B', hB', hmem'⟩
          exact hnoB B hBP hmem
        · obtain ⟨t', ht'⟩ := hM'_iff.mp ⟨t, ht⟩
          exact hnoM t' ht'
  have hhelper_zw : ∀ w : Fin N, w ≠ y → w ≠ z →
      ((coloredLeaveGraph ω').Adj z w ↔
        if Sum.inl w ∈ C then (coloredLeaveGraph ω).Adj y w else (coloredLeaveGraph ω).Adj z w) := by
    intro w hwy hwz
    have hP'_iff : (∃ B' ∈ ω'.P.1, z ∈ B' ∧ w ∈ B') ↔
        (if Sum.inl w ∈ C then ∃ B ∈ ω.P.1, y ∈ B ∧ w ∈ B else ∃ B ∈ ω.P.1, z ∈ B ∧ w ∈ B) := by
      simp only [ω', swapComponent, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨B, hBP, rfl⟩, hzB', hwB'⟩
        have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hwz.symm).mp ⟨hzB', hwB'⟩
        simp [hyz.symm, hwy, hwz] at hp
        rcases hp with ⟨hwC, hyB, _, hwB⟩ | ⟨hw_notC, hzB, hwB⟩
        · simp only [hwC, ↓reduceIte]; exact ⟨B, hBP, hyB, hwB⟩
        · simp only [hw_notC, ↓reduceIte]; exact ⟨B, hBP, hzB, hwB⟩
      · split_ifs with hwC
        · rintro ⟨B, hBP, hyB, hwB⟩
          have hz_not : z ∉ B := by
            intro hzB
            have hBeq : B = {y, z, w} := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                by_contra hxnot
                have h3 : ({y, z, w} : Finset (Fin N)) ⊆ B := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl <;> tauto
                have hcard3 : ({y, z, w} : Finset (Fin N)).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hwz.symm]
                  simp [hyz, hwy.symm]
                have hle := Finset.card_le_card (Finset.insert_subset hx h3)
                rw [Finset.card_insert_of_notMem hxnot, hcard3, ω.P.2.1.1 B hBP] at hle
                omega
              · rw [ω.P.2.1.1 B hBP]; exact Finset.card_le_three
            exact isSwitchClosed_not_mem_yz_triple hC hwy hwz (hBeq ▸ hBP) hwC
          have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hwz.symm).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hwy, hwz, Or.inl ⟨hwC, hyB, hz_not, hwB⟩⟩)))))
          exact ⟨swapBlock y z C B, ⟨B, hBP, rfl⟩, hp⟩
        · rintro ⟨B, hBP, hzB, hwB⟩
          have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hwz.symm).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hwy, hwz, Or.inr ⟨hwC, hzB, hwB⟩⟩)))))
          exact ⟨swapBlock y z C B, ⟨B, hBP, rfl⟩, hp⟩
    have hM'_iff : (∃ t : Fin q, (ω'.M t).mate z = w) ↔
        (if Sum.inl w ∈ C then ∃ t : Fin q, (ω.M t).mate y = w else ∃ t : Fin q, (ω.M t).mate z = w) := by
      simp only [ω', swapComponent]
      constructor
      · rintro ⟨t, ht⟩
        by_cases htC : Sum.inr t ∈ C
        · simp only [htC, ↓reduceIte, Equiv.swap_apply_right] at ht
          have htz : (ω.M t).mate y ≠ z := fun h => isSwitchClosed_not_mem_yz_color hyz hC h htC
          rw [Equiv.swap_apply_of_ne_of_ne ((ω.M t).ne_self y) htz] at ht
          have hwC : Sum.inl w ∈ C := ht ▸ (ht_y_iff t htz).mp htC
          simp only [hwC, ↓reduceIte]; exact ⟨t, ht⟩
        · simp only [htC, ↓reduceIte] at ht
          have htz : (ω.M t).mate y ≠ z := fun h => hwy (by rw [← ht, ← h, (ω.M t).involutive])
          have hw_notC : Sum.inl w ∉ C := fun hwC => htC ((ht_z_iff t htz).mpr (ht ▸ hwC))
          simp only [hw_notC, ↓reduceIte]; exact ⟨t, ht⟩
      · split_ifs with hwC
        · rintro ⟨t, ht⟩
          have htz : (ω.M t).mate y ≠ z := ht.symm ▸ hwz
          have htC : Sum.inr t ∈ C := (ht_y_iff t htz).mpr (ht.symm ▸ hwC)
          refine ⟨t, ?_⟩
          simp only [htC, ↓reduceIte, Equiv.swap_apply_right, ht]
          exact Equiv.swap_apply_of_ne_of_ne hwy hwz
        · rintro ⟨t, ht⟩
          have htz : (ω.M t).mate y ≠ z := fun h => hwy (by rw [← ht, ← h, (ω.M t).involutive])
          have ht_notC : Sum.inr t ∉ C := fun htC => hwC (ht ▸ (ht_z_iff t htz).mp htC)
          exact ⟨t, by simp [ht_notC, ht]⟩
    unfold coloredLeaveGraph leaveGraph
    dsimp only
    split_ifs at hP'_iff hM'_iff ⊢ with hwC
    · constructor
      · intro ⟨⟨_, hnoB⟩, hnoM⟩
        refine ⟨⟨hwy.symm, fun B hBP hmem => ?_⟩, fun t ht => ?_⟩
        · obtain ⟨B', hB', hmem'⟩ := hP'_iff.mpr ⟨B, hBP, hmem⟩
          exact hnoB B' hB' hmem'
        · obtain ⟨t', ht'⟩ := hM'_iff.mpr ⟨t, ht⟩
          exact hnoM t' ht'
      · intro ⟨⟨_, hnoB⟩, hnoM⟩
        refine ⟨⟨hwz.symm, fun B' hB' hmem' => ?_⟩, fun t ht => ?_⟩
        · obtain ⟨B, hBP, hmem⟩ := hP'_iff.mp ⟨B', hB', hmem'⟩
          exact hnoB B hBP hmem
        · obtain ⟨t', ht'⟩ := hM'_iff.mp ⟨t, ht⟩
          exact hnoM t' ht'
    · constructor
      · intro ⟨⟨_, hnoB⟩, hnoM⟩
        refine ⟨⟨hwz.symm, fun B hBP hmem => ?_⟩, fun t ht => ?_⟩
        · obtain ⟨B', hB', hmem'⟩ := hP'_iff.mpr ⟨B, hBP, hmem⟩
          exact hnoB B' hB' hmem'
        · obtain ⟨t', ht'⟩ := hM'_iff.mpr ⟨t, ht⟩
          exact hnoM t' ht'
      · intro ⟨⟨_, hnoB⟩, hnoM⟩
        refine ⟨⟨hwz.symm, fun B' hB' hmem' => ?_⟩, fun t ht => ?_⟩
        · obtain ⟨B, hBP, hmem⟩ := hP'_iff.mp ⟨B', hB', hmem'⟩
          exact hnoB B hBP hmem
        · obtain ⟨t', ht'⟩ := hM'_iff.mp ⟨t, ht⟩
          exact hnoM t' ht'
  -- Now dispatch all cases for `(a, b)`.
  by_cases hay : a = y
  · rcases hay.symm with rfl
    by_cases hby : b = y
    · rcases hby.symm with rfl; simp [SimpleGraph.irrefl]
    · by_cases hbz : b = z
      · rcases hbz.symm with rfl
        simp only [ne_eq, not_true_eq_false, hyz, hyz.symm, and_false, false_and, ↓reduceIte]
        have hP'_iff : (∃ B' ∈ ω'.P.1, y ∈ B' ∧ z ∈ B') ↔ (∃ B ∈ ω.P.1, y ∈ B ∧ z ∈ B) := by
          simp only [ω', swapComponent, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨B, hBP, rfl⟩, hy', hz'⟩
            have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hyz).mp ⟨hy', hz'⟩
            simp [hyz, hyz.symm] at hp
            exact ⟨B, hBP, hp⟩
          · rintro ⟨B, hBP, hyB, hzB⟩
            have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hyz).mpr
              (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hyB, hzB⟩))
            exact ⟨swapBlock y z C B, ⟨B, hBP, rfl⟩, hp⟩
        have hM'_iff : (∃ t : Fin q, (ω'.M t).mate y = z) ↔ (∃ t : Fin q, (ω.M t).mate y = z) := by
          simp only [ω', swapComponent]
          constructor
          · rintro ⟨t, ht⟩
            by_cases htC : Sum.inr t ∈ C
            · simp only [htC, ↓reduceIte, Equiv.swap_apply_left] at ht
              have h1 : (ω.M t).mate z = y := by
                have := congrArg (Equiv.swap y z) ht; simpa using this
              have h2 : (ω.M t).mate y = z := by rw [← h1, (ω.M t).involutive]
              exact (isSwitchClosed_not_mem_yz_color hyz hC h2 htC).elim
            · simp only [htC, ↓reduceIte] at ht; exact ⟨t, ht⟩
          · rintro ⟨t, ht⟩
            have htC := isSwitchClosed_not_mem_yz_color hyz hC ht
            exact ⟨t, by simp [htC, ht]⟩
        unfold coloredLeaveGraph leaveGraph; dsimp only
        constructor
        · intro ⟨⟨_, hnoB⟩, hnoM⟩
          refine ⟨⟨hyz, fun B hBP hmem => ?_⟩, fun t ht => ?_⟩
          · obtain ⟨B', hB', hmem'⟩ := hP'_iff.mpr ⟨B, hBP, hmem⟩; exact hnoB B' hB' hmem'
          · obtain ⟨t', ht'⟩ := hM'_iff.mpr ⟨t, ht⟩; exact hnoM t' ht'
        · intro ⟨⟨_, hnoB⟩, hnoM⟩
          refine ⟨⟨hyz, fun B' hB' hmem' => ?_⟩, fun t ht => ?_⟩
          · obtain ⟨B, hBP, hmem⟩ := hP'_iff.mp ⟨B', hB', hmem'⟩; exact hnoB B hBP hmem
          · obtain ⟨t', ht'⟩ := hM'_iff.mp ⟨t, ht⟩; exact hnoM t' ht'
      · simp only [ne_eq, hby, hbz, not_false_eq_true, and_self, ↓reduceIte]
        exact hhelper_yw b hby hbz
  · by_cases haz : a = z
    · rcases haz.symm with rfl
      by_cases hby : b = y
      · rcases hby.symm with rfl
        rw [SimpleGraph.adj_comm (coloredLeaveGraph ω'), SimpleGraph.adj_comm (coloredLeaveGraph ω)]
        simp only [ne_eq, not_true_eq_false, hyz, hyz.symm, and_false, false_and, ↓reduceIte]
        -- Reuse the `(y, z)` case by symmetry!
        have hP'_iff : (∃ B' ∈ ω'.P.1, y ∈ B' ∧ z ∈ B') ↔ (∃ B ∈ ω.P.1, y ∈ B ∧ z ∈ B) := by
          simp only [ω', swapComponent, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨B, hBP, rfl⟩, hy', hz'⟩
            have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hyz).mp ⟨hy', hz'⟩
            simp [hyz, hyz.symm] at hp
            exact ⟨B, hBP, hp⟩
          · rintro ⟨B, hBP, hyB, hzB⟩
            have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hyz).mpr
              (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hyB, hzB⟩))
            exact ⟨swapBlock y z C B, ⟨B, hBP, rfl⟩, hp⟩
        have hM'_iff : (∃ t : Fin q, (ω'.M t).mate y = z) ↔ (∃ t : Fin q, (ω.M t).mate y = z) := by
          simp only [ω', swapComponent]
          constructor
          · rintro ⟨t, ht⟩
            by_cases htC : Sum.inr t ∈ C
            · simp only [htC, ↓reduceIte, Equiv.swap_apply_left] at ht
              have h1 : (ω.M t).mate z = y := by
                have := congrArg (Equiv.swap y z) ht; simpa using this
              have h2 : (ω.M t).mate y = z := by rw [← h1, (ω.M t).involutive]
              exact (isSwitchClosed_not_mem_yz_color hyz hC h2 htC).elim
            · simp only [htC, ↓reduceIte] at ht; exact ⟨t, ht⟩
          · rintro ⟨t, ht⟩
            have htC := isSwitchClosed_not_mem_yz_color hyz hC ht
            exact ⟨t, by simp [htC, ht]⟩
        unfold coloredLeaveGraph leaveGraph; dsimp only
        constructor
        · intro ⟨⟨_, hnoB⟩, hnoM⟩
          refine ⟨⟨hyz, fun B hBP hmem => ?_⟩, fun t ht => ?_⟩
          · obtain ⟨B', hB', hmem'⟩ := hP'_iff.mpr ⟨B, hBP, hmem⟩; exact hnoB B' hB' hmem'
          · obtain ⟨t', ht'⟩ := hM'_iff.mpr ⟨t, ht⟩; exact hnoM t' ht'
        · intro ⟨⟨_, hnoB⟩, hnoM⟩
          refine ⟨⟨hyz, fun B' hB' hmem' => ?_⟩, fun t ht => ?_⟩
          · obtain ⟨B, hBP, hmem⟩ := hP'_iff.mp ⟨B', hB', hmem'⟩; exact hnoB B hBP hmem
          · obtain ⟨t', ht'⟩ := hM'_iff.mp ⟨t, ht⟩; exact hnoM t' ht'
      · by_cases hbz : b = z
        · rcases hbz.symm with rfl; simp [SimpleGraph.irrefl]
        · simp only [ne_eq, hyz.symm, hby, hbz, not_false_eq_true, false_and, and_self, ↓reduceIte]
          exact hhelper_zw b hby hbz
    · by_cases hby : b = y
      · rcases hby.symm with rfl
        simp only [ne_eq, hay, haz, not_false_eq_true, false_and, and_self, ↓reduceIte]
        rw [SimpleGraph.adj_comm (coloredLeaveGraph ω')]
        exact hhelper_yw a hay haz
      · by_cases hbz : b = z
        · rcases hbz.symm with rfl
          simp only [ne_eq, hay, haz, hyz.symm, not_false_eq_true, false_and, and_self, ↓reduceIte]
          rw [SimpleGraph.adj_comm (coloredLeaveGraph ω')]
          exact hhelper_zw a hay haz
        · simp only [hay, haz, hby, hbz, false_and, ↓reduceIte]
          by_cases hab : a = b
          · subst hab; simp [SimpleGraph.irrefl]
          · have hP'_iff : (∃ B' ∈ ω'.P.1, a ∈ B' ∧ b ∈ B') ↔ (∃ B ∈ ω.P.1, a ∈ B ∧ b ∈ B) := by
              simp only [ω', swapComponent, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨B, hBP, rfl⟩, ha', hb'⟩
                have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hab).mp ⟨ha', hb'⟩
                simp [hay, haz, hby, hbz] at hp
                exact ⟨B, hBP, hp⟩
              · rintro ⟨B, hBP, haB, hbB⟩
                have hp := (pair_mem_swapBlock_iff ω hyz hC hBP hab).mpr
                  (Or.inl ⟨hay, haz, hby, hbz, haB, hbB⟩)
                exact ⟨swapBlock y z C B, ⟨B, hBP, rfl⟩, hp⟩
            have hM'_iff : (∃ t : Fin q, (ω'.M t).mate a = b) ↔ (∃ t : Fin q, (ω.M t).mate a = b) := by
              simp only [ω', swapComponent]
              constructor
              · rintro ⟨t, ht⟩
                by_cases htC : Sum.inr t ∈ C
                · simp only [htC, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hay haz] at ht
                  have : (ω.M t).mate a = b := by
                    have := congrArg (Equiv.swap y z) ht
                    simpa [Equiv.swap_apply_of_ne_of_ne hby hbz] using this
                  exact ⟨t, this⟩
                · simp only [htC, ↓reduceIte] at ht; exact ⟨t, ht⟩
              · rintro ⟨t, ht⟩
                refine ⟨t, ?_⟩
                split_ifs
                · rw [Equiv.swap_apply_of_ne_of_ne hay haz, ht, Equiv.swap_apply_of_ne_of_ne hby hbz]
                · exact ht
            unfold coloredLeaveGraph leaveGraph; dsimp only
            constructor
            · intro ⟨⟨_, hnoB⟩, hnoM⟩
              refine ⟨⟨hab, fun B hBP hmem => ?_⟩, fun t ht => ?_⟩
              · obtain ⟨B', hB', hmem'⟩ := hP'_iff.mpr ⟨B, hBP, hmem⟩; exact hnoB B' hB' hmem'
              · obtain ⟨t', ht'⟩ := hM'_iff.mpr ⟨t, ht⟩; exact hnoM t' ht'
            · intro ⟨⟨_, hnoB⟩, hnoM⟩
              refine ⟨⟨hab, fun B' hB' hmem' => ?_⟩, fun t ht => ?_⟩
              · obtain ⟨B, hBP, hmem⟩ := hP'_iff.mp ⟨B', hB', hmem'⟩; exact hnoB B hBP hmem
              · obtain ⟨t', ht'⟩ := hM'_iff.mp ⟨t, ht⟩; exact hnoM t' ht'

/-- `hatLink` at anchor `y` under `swapComponent` swaps `hatLink ω y z` and `hatLink ω z y` on `C`. -/
theorem swapComponent_hatLink_left {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) :
    let ω' := swapComponent ω hyz C hC
    hatLink ω' y z = PartialInv.swapOn (hatLink ω y z) (hatLink ω z y) C hC.2 := by
  classical
  intro ω'
  have hcheck : ∀ (a b : AugV N q),
      ((hatLink ω' y z).toFun a = some b ↔
        (PartialInv.swapOn (hatLink ω y z) (hatLink ω z y) C hC.2).toFun a = some b) := by
    intro a b
    have hlink_char : ∀ (τ : ColoredPacking N i q) (p r : Fin N) (x v : AugV N q),
        p ≠ r →
        ((hatLink τ p r).toFun x = some v ↔
          (∃ u w : Fin N, x = Sum.inl u ∧ v = Sum.inl w ∧
            u ≠ p ∧ u ≠ r ∧ w ≠ p ∧ w ≠ r ∧ ({p, u, w} : Finset (Fin N)) ∈ τ.P.1) ∨
          (∃ u : Fin N, ∃ t : Fin q, x = Sum.inl u ∧ v = Sum.inr t ∧
            u ≠ p ∧ u ≠ r ∧ (τ.M t).mate p = u) ∨
          (∃ t : Fin q, ∃ u : Fin N, x = Sum.inr t ∧ v = Sum.inl u ∧
            (τ.M t).mate p ≠ r ∧ (τ.M t).mate p = u)) := by
      intro τ p r x v hpr
      cases x with
      | inl u =>
        unfold hatLink; dsimp only
        by_cases hu : u = p ∨ u = r
        · simp only [hu, ↓reduceDIte, reduceCtorEq, false_iff]
          rintro (⟨_, _, hx, _, hup, hur, _⟩ | ⟨_, _, hx, _, hup, hur, _⟩ | ⟨_, _, hx, _⟩)
          · rcases Sum.inl.inj hx with rfl; rcases hu with rfl | rfl <;> tauto
          · rcases Sum.inl.inj hx with rfl; rcases hu with rfl | rfl <;> tauto
          · cases hx
        · push Not at hu
          have hnot_or : ¬(u = p ∨ u = r) := by tauto
          simp only [hnot_or, ↓reduceDIte]
          split_ifs with hord hcol
          · constructor
            · intro h
              have hv : v = Sum.inl hord.choose := (Option.some.inj h).symm
              have hs := hord.choose_spec
              exact Or.inl ⟨u, hord.choose, rfl, hv, hu.1, hu.2, hs.1, hs.2.1, hs.2.2⟩
            · rintro (⟨u', w, hu', rfl, _, _, hwp, hwr, hmem⟩ | ⟨u', t, hu', rfl, _, _, ht⟩ | ⟨_, _, hx, _⟩)
              · rcases Sum.inl.inj hu' with rfl
                congr 1; congr 1
                have hs := hord.choose_spec
                have hBeq := isPartialSTS_unique_block τ.P.2.1 hu.1.symm hs.2.2 (by simp) (by simp)
                  hmem (by simp) (by simp)
                have hmem' : hord.choose ∈ ({p, u, w} : Finset (Fin N)) := by rw [← hBeq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
                rcases hmem' with h1 | h2 | h3
                · exact (hs.1 h1).elim
                · have hc : ({p, u, hord.choose} : Finset (Fin N)).card = 3 := τ.P.2.1.1 _ hs.2.2
                  rw [h2] at hc
                  have hle : ({p, u, u} : Finset (Fin N)).card ≤ 2 := by
                    have : ({p, u, u} : Finset (Fin N)) = {p, u} := by ext q; simp
                    rw [this]; exact Finset.card_le_two
                  omega
                · exact h3
              · rcases Sum.inl.inj hu' with rfl
                exfalso
                have hs := hord.choose_spec
                exact ((τ.M t).adj p).2 _ hs.2.2 ⟨by simp, by simp [ht]⟩
              · cases hx
          · constructor
            · intro h
              have hv : v = Sum.inr hcol.choose := (Option.some.inj h).symm
              exact Or.inr (Or.inl ⟨u, hcol.choose, rfl, hv, hu.1, hu.2, hcol.choose_spec⟩)
            · rintro (⟨u', w, hu', _, _, _, hwp, hwr, hmem⟩ | ⟨u', t, hu', rfl, _, _, ht⟩ | ⟨_, _, hx, _⟩)
              · rcases Sum.inl.inj hu' with rfl
                exact (hord ⟨w, hwp, hwr, hmem⟩).elim
              · rcases Sum.inl.inj hu' with rfl
                congr 1; congr 1
                by_contra hne_t
                exact τ.disj hcol.choose t hne_t p (hcol.choose_spec.trans ht.symm)
              · cases hx
          · constructor
            · intro h; cases h
            · rintro (⟨u', w, hu', _, _, _, hwp, hwr, hmem⟩ | ⟨u', t, hu', _, _, _, ht⟩ | ⟨_, _, hx, _⟩)
              · rcases Sum.inl.inj hu' with rfl
                exact (hord ⟨w, hwp, hwr, hmem⟩).elim
              · rcases Sum.inl.inj hu' with rfl
                exact (hcol ⟨t, ht⟩).elim
              · cases hx
      | inr t =>
        unfold hatLink; dsimp only
        split_ifs with htr
        · simp only [false_iff]
          rintro (⟨_, _, hx, _⟩ | ⟨_, _, hx, _⟩ | ⟨t', _, hx, _, hne, _⟩)
          · cases hx
          · cases hx
          · rcases Sum.inr.inj hx with rfl; exact hne htr
        · constructor
          · intro h
            have hv : v = Sum.inl ((τ.M t).mate p) := (Option.some.inj h).symm
            exact Or.inr (Or.inr ⟨t, (τ.M t).mate p, rfl, hv, htr, rfl⟩)
          · rintro (⟨_, _, hx, _⟩ | ⟨_, _, hx, _⟩ | ⟨t', u, hx, rfl, _, hu⟩)
            · cases hx
            · cases hx
            · rcases Sum.inr.inj hx with rfl; rw [hu]
    rw [hlink_char ω' y z a b hyz]
    unfold PartialInv.swapOn; dsimp only
    by_cases haC : a ∈ C
    · simp only [haC, ↓reduceIte]
      rw [hlink_char ω z y a b hyz.symm]
      constructor
      · rintro (⟨u, w, rfl, rfl, huy, huz, hwy, hwz, hmem⟩ |
                ⟨u, t, rfl, rfl, huy, huz, ht⟩ |
                ⟨t, u, rfl, rfl, htz, ht⟩)
        · obtain ⟨B, hBP, hBeq⟩ := Finset.mem_image.mp hmem
          have hp := (pair_mem_swapBlock_iff ω hyz hC hBP huy.symm).mp
            ⟨by rw [hBeq]; simp, by rw [hBeq]; simp⟩
          simp [hyz, huy, huz] at hp
          rcases hp with ⟨_, hzB, hy_not, huB⟩ | ⟨hno, _, _⟩
          · rcases swapBlock_iff_mem_C_z ω hC hBP hzB hy_not huB huz with ⟨hsw, _⟩ | ⟨_, hno⟩
            · have hB_eq : B = {z, u, w} := by
                have h1 : B.image (Equiv.swap y z) = {y, u, w} := hsw.symm.trans hBeq
                ext x
                have : Equiv.swap y z x ∈ B.image (Equiv.swap y z) ↔ x ∈ B := by
                  simp only [Finset.mem_image]
                  exact ⟨fun ⟨a, ha, h⟩ => by
                    have : a = x := by simpa using congrArg (Equiv.swap y z) h
                    exact this ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
                rw [← this, h1]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (h | h | h)
                  · left; have := congrArg (Equiv.swap y z) h; simpa using this
                  · right; left; have := congrArg (Equiv.swap y z) h
                    simpa [Equiv.swap_apply_of_ne_of_ne huy huz] using this
                  · right; right; have := congrArg (Equiv.swap y z) h
                    simpa [Equiv.swap_apply_of_ne_of_ne hwy hwz] using this
                · rintro (hx | hx | hx) <;> rw [hx]
                  · left; exact Equiv.swap_apply_right y z
                  · right; left; exact Equiv.swap_apply_of_ne_of_ne huy huz
                  · right; right; exact Equiv.swap_apply_of_ne_of_ne hwy hwz
              exact Or.inl ⟨u, w, rfl, rfl, huz, huy, hwz, hwy, hB_eq ▸ hBP⟩
            · exact (hno haC).elim
          · exact (hno haC).elim
        · dsimp only [ω', swapComponent] at ht
          by_cases htC : Sum.inr t ∈ C
          · simp only [htC, ↓reduceIte, Equiv.swap_apply_left] at ht
            have htz : (ω.M t).mate y ≠ z := fun h => isSwitchClosed_not_mem_yz_color hyz hC h htC
            have htz' : (ω.M t).mate z ≠ y := fun h => htz (by rw [← h, (ω.M t).involutive])
            rw [Equiv.swap_apply_of_ne_of_ne htz' ((ω.M t).ne_self z)] at ht
            exact Or.inr (Or.inl ⟨u, t, rfl, rfl, huz, huy, ht⟩)
          · simp only [htC, ↓reduceIte] at ht
            have hlink : (hatLink ω y z).toFun (Sum.inr t) = some (Sum.inl u) := by
              unfold hatLink; simp [ht, huz]
            exact (htC (hC.2 _ haC true _ ((hatLink ω y z).symm _ _ hlink))).elim
        · dsimp only [ω', swapComponent] at htz ht
          simp only [haC, ↓reduceIte, Equiv.swap_apply_left] at htz ht
          have hmyz : (ω.M t).mate y ≠ z := fun h => isSwitchClosed_not_mem_yz_color hyz hC h haC
          have hmzy : (ω.M t).mate z ≠ y := fun h => hmyz (by rw [← h, (ω.M t).involutive])
          rw [Equiv.swap_apply_of_ne_of_ne hmzy ((ω.M t).ne_self z)] at ht
          exact Or.inr (Or.inr ⟨t, u, rfl, rfl, hmzy, ht⟩)
      · rintro (⟨u, w, rfl, rfl, huz, huy, hwz, hwy, hmem⟩ |
                ⟨u, t, rfl, rfl, huz, huy, ht⟩ |
                ⟨t, u, rfl, rfl, hty, ht⟩)
        · have hy_not : y ∉ ({z, u, w} : Finset (Fin N)) := by simp [hyz, huy.symm, hwy.symm]
          rcases swapBlock_iff_mem_C_z ω hC hmem (by simp) hy_not (by simp) huz with ⟨hsw, _⟩ | ⟨_, hno⟩
          · have himg : ({z, u, w} : Finset (Fin N)).image (Equiv.swap y z) = {y, u, w} := by
              ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨a, ha, rfl⟩
                rcases ha with ha | ha | ha <;> rw [ha]
                · left; exact Equiv.swap_apply_right y z
                · right; left; exact Equiv.swap_apply_of_ne_of_ne huy huz
                · right; right; exact Equiv.swap_apply_of_ne_of_ne hwy hwz
              · rintro (hx | hx | hx) <;> rw [hx]
                · exact ⟨z, Or.inl rfl, Equiv.swap_apply_right y z⟩
                · exact ⟨u, Or.inr (Or.inl rfl), Equiv.swap_apply_of_ne_of_ne huy huz⟩
                · exact ⟨w, Or.inr (Or.inr rfl), Equiv.swap_apply_of_ne_of_ne hwy hwz⟩
            have hmem' : ({y, u, w} : Finset (Fin N)) ∈ ω'.P.1 := by
              rw [← himg, ← hsw]; exact Finset.mem_image_of_mem _ hmem
            exact Or.inl ⟨u, w, rfl, rfl, huy, huz, hwy, hwz, hmem'⟩
          · exact (hno haC).elim
        · have htz' : (ω.M t).mate z ≠ y := ht.symm ▸ huy
          have hlink : (hatLink ω z y).toFun (Sum.inr t) = some (Sum.inl u) := by
            unfold hatLink; simp [ht, huy]
          have htC : Sum.inr t ∈ C := hC.2 _ haC false _ ((hatLink ω z y).symm _ _ hlink)
          refine Or.inr (Or.inl ⟨u, t, rfl, rfl, huy, huz, ?_⟩)
          dsimp only [ω', swapComponent]
          simp only [htC, ↓reduceIte, Equiv.swap_apply_left, ht]
          exact Equiv.swap_apply_of_ne_of_ne huy huz
        · refine Or.inr (Or.inr ⟨t, u, rfl, rfl, ?_, ?_⟩)
          · dsimp only [ω', swapComponent]
            simp only [haC, ↓reduceIte, Equiv.swap_apply_left]
            intro h
            have h1 : (ω.M t).mate z = y := by
              have := congrArg (Equiv.swap y z) h; simpa using this
            exact hty h1
          · dsimp only [ω', swapComponent]
            simp only [haC, ↓reduceIte, Equiv.swap_apply_left, ht]
            have huz : u ≠ z := ht ▸ (ω.M t).ne_self z
            exact Equiv.swap_apply_of_ne_of_ne (ht ▸ hty) huz
    · simp only [haC, ↓reduceIte]
      rw [hlink_char ω y z a b hyz]
      constructor
      · rintro (⟨u, w, rfl, rfl, huy, huz, hwy, hwz, hmem⟩ |
                ⟨u, t, rfl, rfl, huy, huz, ht⟩ |
                ⟨t, u, rfl, rfl, htz, ht⟩)
        · obtain ⟨B, hBP, hBeq⟩ := Finset.mem_image.mp hmem
          have hp := (pair_mem_swapBlock_iff ω hyz hC hBP huy.symm).mp
            ⟨by rw [hBeq]; simp, by rw [hBeq]; simp⟩
          simp [hyz, huy, huz] at hp
          rcases hp with ⟨huC, _, _, _⟩ | ⟨_, hyB, huB⟩
          · exact (haC huC).elim
          · have hz_not : z ∉ B := by
              intro hzB
              have hBeq' : B = {y, z, u} := by
                apply Finset.eq_of_subset_of_card_le
                · intro x hx
                  by_contra hxnot
                  have h3 : ({y, z, u} : Finset (Fin N)) ⊆ B := by
                    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with rfl | rfl | rfl <;> tauto
                  have hcard3 : ({y, z, u} : Finset (Fin N)).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_pair huz.symm]
                    simp [hyz, huy.symm]
                  have hle := Finset.card_le_card (Finset.insert_subset hx h3)
                  rw [Finset.card_insert_of_notMem hxnot, hcard3, ω.P.2.1.1 B hBP] at hle
                  omega
                · rw [ω.P.2.1.1 B hBP]; exact Finset.card_le_three
              have hno : swapBlock y z C B = B := by
                unfold swapBlock
                have hnot : ¬(((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C)) := by
                  rintro ⟨(⟨_, h⟩ | ⟨_, h⟩), _⟩ <;> tauto
                simp only [hnot, ↓reduceIte]
              rw [hno, hBeq'] at hBeq
              have : z ∈ ({y, u, w} : Finset (Fin N)) := by rw [← hBeq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h1 | h2 | h3
              · exact hyz h1.symm
              · exact huz h2.symm
              · exact hwz h3.symm
            rcases swapBlock_iff_mem_C_y ω hC hBP hyB hz_not huB huy with ⟨_, huC⟩ | ⟨hno, _⟩
            · exact (haC huC).elim
            · rw [hno] at hBeq
              exact Or.inl ⟨u, w, rfl, rfl, huy, huz, hwy, hwz, hBeq ▸ hBP⟩
        · dsimp only [ω', swapComponent] at ht
          by_cases htC : Sum.inr t ∈ C
          · simp only [htC, ↓reduceIte, Equiv.swap_apply_left] at ht
            have htz : (ω.M t).mate y ≠ z := fun h => isSwitchClosed_not_mem_yz_color hyz hC h htC
            have htz' : (ω.M t).mate z ≠ y := fun h => htz (by rw [← h, (ω.M t).involutive])
            rw [Equiv.swap_apply_of_ne_of_ne htz' ((ω.M t).ne_self z)] at ht
            have hlink : (hatLink ω z y).toFun (Sum.inr t) = some (Sum.inl u) := by
              unfold hatLink; simp [ht, huy]
            exact (haC (hC.2 _ htC false _ hlink)).elim
          · simp only [htC, ↓reduceIte] at ht
            exact Or.inr (Or.inl ⟨u, t, rfl, rfl, huy, huz, ht⟩)
        · dsimp only [ω', swapComponent] at htz ht
          simp only [haC, ↓reduceIte] at htz ht
          exact Or.inr (Or.inr ⟨t, u, rfl, rfl, htz, ht⟩)
      · rintro (⟨u, w, rfl, rfl, huy, huz, hwy, hwz, hmem⟩ |
                ⟨u, t, rfl, rfl, huy, huz, ht⟩ |
                ⟨t, u, rfl, rfl, htz, ht⟩)
        · have hz_not : z ∉ ({y, u, w} : Finset (Fin N)) := by simp [hyz.symm, huz.symm, hwz.symm]
          rcases swapBlock_iff_mem_C_y ω hC hmem (by simp) hz_not (by simp) huy with ⟨_, huC⟩ | ⟨hno, _⟩
          · exact (haC huC).elim
          · have hmem' : ({y, u, w} : Finset (Fin N)) ∈ ω'.P.1 := by
              rw [← hno]; exact Finset.mem_image_of_mem _ hmem
            exact Or.inl ⟨u, w, rfl, rfl, huy, huz, hwy, hwz, hmem'⟩
        · have ht_notC : Sum.inr t ∉ C := by
            intro htC
            have hlink : (hatLink ω y z).toFun (Sum.inr t) = some (Sum.inl u) := by
              unfold hatLink; simp [ht, huz]
            exact haC (hC.2 _ htC true _ hlink)
          exact Or.inr (Or.inl ⟨u, t, rfl, rfl, huy, huz, by simp [ω', swapComponent, ht_notC, ht]⟩)
        · exact Or.inr (Or.inr ⟨t, u, rfl, rfl, by simp [ω', swapComponent, haC, htz],
            by simp [ω', swapComponent, haC, ht]⟩)
  apply PartialInv.ext; funext a
  cases h1 : (hatLink ω' y z).toFun a with
  | none =>
    cases h2 : (PartialInv.swapOn (hatLink ω y z) (hatLink ω z y) C hC.2).toFun a with
    | none => rfl
    | some b => rw [(hcheck a b).mpr h2] at h1; cases h1
  | some b => exact ((hcheck a b).mp h1).symm

lemma isSwitchClosed_symm {N i q : ℕ} {ω : ColoredPacking N i q} {y z : Fin N}
    {C : Finset (AugV N q)} (hC : IsSwitchClosed ω y z C) :
    IsSwitchClosed ω z y C := by
  refine ⟨fun u hu => ?_, fun u hu c u' hs => ?_⟩
  · rw [PartialInv.pairDeg_comm]; exact hC.1 u hu
  · have : (PartialInv.stepMap (hatLink ω y z) (hatLink ω z y) (!c)).toFun u = some u' := by
      cases c <;> exact hs
    exact hC.2 u hu (!c) u' this

lemma swapComponent_symm {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) :
    swapComponent ω hyz C hC = swapComponent ω hyz.symm C (isSwitchClosed_symm hC) := by
  apply ColoredPacking.eq_of_P_M
  · dsimp only [swapComponent]
    congr 1; funext B
    unfold swapBlock
    have hsw : Equiv.swap y z = Equiv.swap z y := Equiv.swap_comm y z
    have hcond_iff :
        (((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C)) ↔
        (((z ∈ B ∧ y ∉ B) ∨ (y ∈ B ∧ z ∉ B)) ∧ (∃ u ∈ B, u ≠ z ∧ u ≠ y ∧ Sum.inl u ∈ C)) := by
      constructor <;> rintro ⟨h1, u, hu, h2, h3, h4⟩ <;> exact ⟨h1.symm, u, hu, h3, h2, h4⟩
    rw [hsw]
    by_cases h1 : ((y ∈ B ∧ z ∉ B) ∨ (z ∈ B ∧ y ∉ B)) ∧ (∃ u ∈ B, u ≠ y ∧ u ≠ z ∧ Sum.inl u ∈ C)
    · have h2 := hcond_iff.mp h1; simp only [h1, h2]
    · have h2 : ¬(((z ∈ B ∧ y ∉ B) ∨ (y ∈ B ∧ z ∉ B)) ∧ (∃ u ∈ B, u ≠ z ∧ u ≠ y ∧ Sum.inl u ∈ C)) :=
        fun h => h1 (hcond_iff.mpr h)
      simp only [h1, h2]
  · intro t a
    dsimp only [swapComponent]
    rw [Equiv.swap_comm y z]

theorem swapComponent_hatLink_right {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) :
    let ω' := swapComponent ω hyz C hC
    hatLink ω' z y = PartialInv.swapOn (hatLink ω z y) (hatLink ω y z) C (isSwitchClosed_symm hC).2 := by
  intro ω'
  dsimp only [ω']
  rw [swapComponent_symm ω hyz C hC]
  exact swapComponent_hatLink_left ω hyz.symm C (isSwitchClosed_symm hC)

/-- `C` remains switch-closed in `swapComponent ω hyz C hC`. -/
lemma swapComponent_isSwitchClosed {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) :
    IsSwitchClosed (swapComponent ω hyz C hC) y z C := by
  have hl := swapComponent_hatLink_left ω hyz C hC
  have hr := swapComponent_hatLink_right ω hyz C hC
  refine ⟨fun u hu => ?_, fun u hu c u' hs => ?_⟩
  · rw [hl, hr, PartialInv.swapOn_pairDeg_eq]
    exact hC.1 u hu
  · rw [hl, hr] at hs
    have : (PartialInv.stepMap (hatLink ω y z) (hatLink ω z y) (!c)).toFun u = some u' := by
      cases c <;> simp [PartialInv.stepMap, PartialInv.swapOn, hu] at hs ⊢ <;> exact hs
    exact hC.2 u hu (!c) u' this

/-- Exact involutivity of `swapComponent` on any switch-closed set `C`. -/
theorem swapComponent_involutive {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) :
    swapComponent (swapComponent ω hyz C hC) hyz C (swapComponent_isSwitchClosed ω hyz C hC) = ω := by
  apply ColoredPacking.eq_of_P_M
  · dsimp only [swapComponent]
    rw [Finset.image_image]
    have hid : swapBlock y z C ∘ swapBlock y z C = id := funext (swapBlock_involutive y z C)
    rw [hid, Finset.image_id]
  · intro t a
    dsimp only [swapComponent]
    split_ifs
    · simp
    · rfl

/-- Under `swapComponent`, `pathVerts` of every degree-1 vertex is preserved identically! -/
lemma swapComponent_pathVerts_eq {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C)
    (v : AugV N q) (hdeg : PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) v = 1) :
    let ω' := swapComponent ω hyz C hC
    PartialInv.pathVerts (hatLink ω' y z) (hatLink ω' z y) v =
      PartialInv.pathVerts (hatLink ω y z) (hatLink ω z y) v := by
  intro ω'
  have hl := swapComponent_hatLink_left ω hyz C hC
  have hr := swapComponent_hatLink_right ω hyz C hC
  dsimp only [ω'] at hl hr ⊢
  rw [hl, hr]
  exact PartialInv.swapOn_pathVerts_eq (hatLink ω y z) (hatLink ω z y) C hC.2 v hdeg

lemma swapComponent_pairDeg_eq {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) (v : AugV N q) :
    let ω' := swapComponent ω hyz C hC
    PartialInv.pairDeg (hatLink ω' y z) (hatLink ω' z y) v =
      PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) v := by
  intro ω'
  have hl := swapComponent_hatLink_left ω hyz C hC
  have hr := swapComponent_hatLink_right ω hyz C hC
  dsimp only [ω'] at hl hr ⊢
  rw [hl, hr]
  exact PartialInv.swapOn_pairDeg_eq (hatLink ω y z) (hatLink ω z y) C hC.2 v

/-- For a switch-closed set `C`, the leave adjacency matrix changes ONLY at `{y, w}` and `{z, w}`
    for degree-1 ordinary vertices `w` with `inl w ∈ C`! -/
theorem swapComponent_leaveAdjMat {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) (a b : Fin N) :
    let ω' := swapComponent ω hyz C hC
    leaveAdjMat ω' a b =
      if a = y ∧ b ≠ y ∧ b ≠ z ∧ Sum.inl b ∈ C then leaveAdjMat ω z b
      else if b = y ∧ a ≠ y ∧ a ≠ z ∧ Sum.inl a ∈ C then leaveAdjMat ω z a
      else if a = z ∧ b ≠ y ∧ b ≠ z ∧ Sum.inl b ∈ C then leaveAdjMat ω y b
      else if b = z ∧ a ≠ y ∧ a ≠ z ∧ Sum.inl a ∈ C then leaveAdjMat ω y a
      else leaveAdjMat ω a b := by
  classical
  intro ω'
  have hadj := swapComponent_leaveAdj_iff ω hyz C hC a b
  dsimp only [ω'] at hadj ⊢
  simp only [leaveAdjMat, graphAdjMat, Matrix.of_apply]
  rw [hadj]
  by_cases h1 : a = y ∧ b ≠ y ∧ b ≠ z
  · by_cases hC1 : Sum.inl b ∈ C
    · simp [h1, hC1]
    · simp [h1, hC1, hyz]
  · by_cases h2 : b = y ∧ a ≠ y ∧ a ≠ z
    · by_cases hC2 : Sum.inl a ∈ C
      · simp [h2, hC2]
      · simp [h2, hC2, hyz, SimpleGraph.adj_comm]
    · by_cases h3 : a = z ∧ b ≠ y ∧ b ≠ z
      · by_cases hC3 : Sum.inl b ∈ C
        · simp [h3, hC3, hyz.symm]
        · simp [h3, hC3, hyz.symm]
      · by_cases h4 : b = z ∧ a ≠ y ∧ a ≠ z
        · by_cases hC4 : Sum.inl a ∈ C
          · simp [h4, hC4, hyz.symm]
          · simp [h4, hC4, hyz.symm, SimpleGraph.adj_comm]
        · have h1' : ¬(a = y ∧ b ≠ y ∧ b ≠ z ∧ Sum.inl b ∈ C) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
          have h2' : ¬(b = y ∧ a ≠ y ∧ a ≠ z ∧ Sum.inl a ∈ C) := fun h => h2 ⟨h.1, h.2.1, h.2.2.1⟩
          have h3' : ¬(a = z ∧ b ≠ y ∧ b ≠ z ∧ Sum.inl b ∈ C) := fun h => h3 ⟨h.1, h.2.1, h.2.2.1⟩
          have h4' : ¬(b = z ∧ a ≠ y ∧ a ≠ z ∧ Sum.inl a ∈ C) := fun h => h4 ⟨h.1, h.2.1, h.2.2.1⟩
          simp [h1, h2, h3, h4, h1', h2', h3', h4']

/-- Degree preservation off `{y, z}` and exact degree shift at `y` and `z` under `swapComponent`
    (Lemma A.1(iv)). -/
theorem swapComponent_degree_off_anchors {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C)
    {u : Fin N} (huy : u ≠ y) (huz : u ≠ z) :
    (coloredLeaveGraph (swapComponent ω hyz C hC)).degree u = (coloredLeaveGraph ω).degree u := by
  have hcast : ((coloredLeaveGraph (swapComponent ω hyz C hC)).degree u : ℝ) =
      ((coloredLeaveGraph ω).degree u : ℝ) := by
    rw [← leaveAdjMat_row_sum, ← leaveAdjMat_row_sum]
    by_cases huC : Sum.inl u ∈ C
    · -- Terms `v ∉ {y, z}` are unchanged; `v = y` and `v = z` swap!
      have hterm : ∀ v : Fin N, leaveAdjMat (swapComponent ω hyz C hC) u v =
          leaveAdjMat ω u (Equiv.swap y z v) := by
        intro v
        rw [swapComponent_leaveAdjMat ω hyz C hC u v]
        by_cases hvy : v = y
        · rcases hvy.symm with rfl; simp [huy, huz, huC, leaveAdjMat_symm]
        · by_cases hvz : v = z
          · rcases hvz.symm with rfl; simp [huy, huz, huC, hyz.symm, leaveAdjMat_symm]
          · simp [huy, huz, hvy, hvz, Equiv.swap_apply_of_ne_of_ne hvy hvz]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.swap y z) (fun v => leaveAdjMat ω u v)
    · apply Finset.sum_congr rfl; intro v _
      rw [swapComponent_leaveAdjMat ω hyz C hC u v]
      simp [huy, huz, huC]
  exact Nat.cast_injective hcast

/-- Exact anchor degree shift under `swapComponent`:
    `d'_y - d_y = d_z - d'_z = ∑_{w : w ∉ {y, z}, inl w ∈ C} (A_{zw} - A_{yw})`. -/
theorem swapComponent_degree_anchors {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) :
    let ω' := swapComponent ω hyz C hC
    ((coloredLeaveGraph ω').degree y : ℝ) - ((coloredLeaveGraph ω).degree y : ℝ) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C),
        (leaveAdjMat ω z w - leaveAdjMat ω y w) ∧
    ((coloredLeaveGraph ω').degree z : ℝ) - ((coloredLeaveGraph ω).degree z : ℝ) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C),
        (leaveAdjMat ω y w - leaveAdjMat ω z w) := by
  intro ω'
  constructor
  · rw [← leaveAdjMat_row_sum, ← leaveAdjMat_row_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C)]
    have hzero : ∑ w ∈ Finset.univ.filter (fun w : Fin N => ¬(w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C)),
        (leaveAdjMat ω' y w - leaveAdjMat ω y w) = 0 := by
      apply Finset.sum_eq_zero; intro w hw
      have hnot := (Finset.mem_filter.mp hw).2
      rw [swapComponent_leaveAdjMat ω hyz C hC y w]
      simp [hnot, hyz]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl; intro w hw
    have hmem := (Finset.mem_filter.mp hw).2
    rw [swapComponent_leaveAdjMat ω hyz C hC y w]
    simp [hmem]
  · rw [← leaveAdjMat_row_sum, ← leaveAdjMat_row_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C)]
    have hzero : ∑ w ∈ Finset.univ.filter (fun w : Fin N => ¬(w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C)),
        (leaveAdjMat ω' z w - leaveAdjMat ω z w) = 0 := by
      apply Finset.sum_eq_zero; intro w hw
      have hnot := (Finset.mem_filter.mp hw).2
      rw [swapComponent_leaveAdjMat ω hyz C hC z w]
      simp [hnot, hyz.symm]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl; intro w hw
    have hmem := (Finset.mem_filter.mp hw).2
    rw [swapComponent_leaveAdjMat ω hyz C hC z w]
    simp [hmem, hyz.symm]

/-- The set of active ordinary endpoints `E_{y,z} = {w ∉ {y, z} | A_{yw} ≠ A_{zw}}`. -/
noncomputable def activeEndpoints {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ leaveAdjMat ω y w ≠ leaveAdjMat ω z w)

/-- Every degree-1 vertex of `hatLink ω y z ∪ hatLink ω z y` is an ordinary vertex `inl w`
    with `w ∈ activeEndpoints ω y z`. -/
lemma pairDeg_eq_one_iff_active {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (v : AugV N q) :
    PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) v = 1 ↔
      ∃ w ∈ activeEndpoints ω y z, v = Sum.inl w := by
  cases v with
  | inr t =>
    rw [colored_switch_color_deg ω hyz t]
    constructor
    · intro h
      by_cases h1 : (ω.M t).mate y = z
      · simp [h1] at h
      · simp [h1] at h
    · rintro ⟨w, _, h⟩; cases h
  | inl w =>
    by_cases hwy : w = y
    · rw [hwy, (colored_switch_anchor_deg ω y z).1]
      simp [activeEndpoints]
    · by_cases hwz : w = z
      · rw [hwz, (colored_switch_anchor_deg ω y z).2]
        simp [activeEndpoints]
      · rw [colored_switch_ordinary_endpoint_iff ω hyz hwy hwz]
        simp [activeEndpoints, hwy, hwz]

/-- The finite set of unoriented nontrivial alternating paths of `hatLink ω y z ∪ hatLink ω z y`. -/
noncomputable def altPaths {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) :
    Finset (Finset (AugV N q)) := by
  classical
  exact (activeEndpoints ω y z).image
    (fun w => PartialInv.pathVerts (hatLink ω y z) (hatLink ω z y) (Sum.inl w))

/-- Endpoints of an alternating path `γ` (the ordinary vertices `w ∈ activeEndpoints` with `inl w ∈ γ`). -/
noncomputable def pathEndpoints {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N)
    (γ : Finset (AugV N q)) : Finset (Fin N) := by
  classical
  exact (activeEndpoints ω y z).filter (fun w => Sum.inl w ∈ γ)

/-- Every path `γ ∈ altPaths ω y z` has exactly 2 distinct ordinary endpoints `{w, w'}`
    (Lemma A.1(iii)). -/
lemma pathEndpoints_card_eq_two {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {γ : Finset (AugV N q)} (hγ : γ ∈ altPaths ω y z) :
    (pathEndpoints ω y z γ).card = 2 := by
  classical
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hγ
  have hdeg : PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) (Sum.inl w) = 1 :=
    (pairDeg_eq_one_iff_active ω hyz (Sum.inl w)).mpr ⟨w, hw, rfl⟩
  have hdeg' : PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y)
      (PartialInv.otherEnd (hatLink ω y z) (hatLink ω z y) (Sum.inl w)) = 1 :=
    PartialInv.pairDeg_otherEnd _ _ _ hdeg
  obtain ⟨w', hw', hother⟩ := (pairDeg_eq_one_iff_active ω hyz _).mp hdeg'
  have hne : w' ≠ w := by
    intro heq
    have := PartialInv.otherEnd_ne_self (hatLink ω y z) (hatLink ω z y) (Sum.inl w) hdeg
    rw [hother, heq] at this; exact this rfl
  have hset : pathEndpoints ω y z
      (PartialInv.pathVerts (hatLink ω y z) (hatLink ω z y) (Sum.inl w)) = {w, w'} := by
    ext u
    simp only [pathEndpoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hu_act, hu_mem⟩
      have hu_deg : PartialInv.pairDeg (hatLink ω y z) (hatLink ω z y) (Sum.inl u) = 1 :=
        (pairDeg_eq_one_iff_active ω hyz _).mpr ⟨u, hu_act, rfl⟩
      rcases PartialInv.pathVerts_eq_of_mem_deg_one _ _ hdeg hu_deg hu_mem with h1 | h2
      · exact Or.inl (Sum.inl.inj h1)
      · rw [hother] at h2; exact Or.inr (Sum.inl.inj h2)
    · rintro (rfl | rfl)
      · exact ⟨hw, PartialInv.self_mem_pathVerts _ _ _⟩
      · exact ⟨hw', hother ▸ PartialInv.otherEnd_mem_pathVerts _ _ _⟩
  rw [hset, Finset.card_pair hne.symm]

/-- Any `γ ∈ altPaths ω y z` is switch-closed. -/
lemma altPaths_isSwitchClosed {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {γ : Finset (AugV N q)} (hγ : γ ∈ altPaths ω y z) :
    IsSwitchClosed ω y z γ := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hγ
  have hdeg := (pairDeg_eq_one_iff_active ω hyz (Sum.inl w)).mpr ⟨w, hw, rfl⟩
  exact pathVerts_isSwitchClosed ω hdeg

/-- Two distinct paths in `altPaths ω y z` are disjoint. -/
lemma altPaths_disjoint {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {γ₁ γ₂ : Finset (AugV N q)} (h1 : γ₁ ∈ altPaths ω y z)
    (h2 : γ₂ ∈ altPaths ω y z) (hne : γ₁ ≠ γ₂) : Disjoint γ₁ γ₂ := by
  obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp h2
  have hd1 := (pairDeg_eq_one_iff_active ω hyz (Sum.inl w₁)).mpr ⟨w₁, hw₁, rfl⟩
  have hd2 := (pairDeg_eq_one_iff_active ω hyz (Sum.inl w₂)).mpr ⟨w₂, hw₂, rfl⟩
  rcases PartialInv.pathVerts_disjoint_or_eq _ _ hd1 hd2 with heq | hdisj
  · exact (hne heq).elim
  · exact hdisj

/-- Every active endpoint `w ∈ activeEndpoints ω y z` belongs to a unique `γ ∈ altPaths ω y z`. -/
lemma activeEndpoint_unique_path {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {w : Fin N} (hw : w ∈ activeEndpoints ω y z) :
    ∃! γ ∈ altPaths ω y z, w ∈ pathEndpoints ω y z γ := by
  refine ⟨PartialInv.pathVerts (hatLink ω y z) (hatLink ω z y) (Sum.inl w),
    ⟨Finset.mem_image_of_mem _ hw, Finset.mem_filter.mpr ⟨hw, PartialInv.self_mem_pathVerts _ _ _⟩⟩,
    ?_⟩
  intro γ ⟨hγ, hwγ⟩
  by_contra hne
  have hdisj := altPaths_disjoint ω hyz hγ (Finset.mem_image_of_mem _ hw) hne
  exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hwγ).2 (PartialInv.self_mem_pathVerts _ _ _)

/-- Net degree charge `∑_{w ∈ pathEndpoints ω y z γ} (A_{yw} - A_{zw}) ∈ {-2, 0, 2}` of a path `γ`. -/
noncomputable def pathCharge {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N)
    (γ : Finset (AugV N q)) : ℝ :=
  ∑ w ∈ pathEndpoints ω y z γ, (leaveAdjMat ω y w - leaveAdjMat ω z w)

/-- Opposite-end paths (`charge = 0`), same-side `+`-paths (`charge = 2`), and `-`-paths (`charge = -2`). -/
noncomputable def oppPaths {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) :
    Finset (Finset (AugV N q)) := by
  classical
  exact (altPaths ω y z).filter (fun γ => pathCharge ω y z γ = 0)

noncomputable def posPaths {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) :
    Finset (Finset (AugV N q)) := by
  classical
  exact (altPaths ω y z).filter (fun γ => pathCharge ω y z γ = 2)

noncomputable def negPaths {N i q : ℕ} (ω : ColoredPacking N i q) (y z : Fin N) :
    Finset (Finset (AugV N q)) := by
  classical
  exact (altPaths ω y z).filter (fun γ => pathCharge ω y z γ = -2)

/-- Every path `γ ∈ altPaths ω y z` has charge in `{-2, 0, 2}`. -/
lemma pathCharge_trichotomy {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {γ : Finset (AugV N q)} (hγ : γ ∈ altPaths ω y z) :
    pathCharge ω y z γ = 0 ∨ pathCharge ω y z γ = 2 ∨ pathCharge ω y z γ = -2 := by
  obtain ⟨w₁, w₂, hne, hset⟩ := Finset.card_eq_two.mp (pathEndpoints_card_eq_two ω hyz hγ)
  unfold pathCharge
  rw [hset, Finset.sum_pair hne]
  have h1 : w₁ ∈ activeEndpoints ω y z :=
    (Finset.mem_filter.mp (show w₁ ∈ pathEndpoints ω y z γ by rw [hset]; simp)).1
  have h2 : w₂ ∈ activeEndpoints ω y z :=
    (Finset.mem_filter.mp (show w₂ ∈ pathEndpoints ω y z γ by rw [hset]; simp)).1
  have hne1 : leaveAdjMat ω y w₁ ≠ leaveAdjMat ω z w₁ := (Finset.mem_filter.mp h1).2.2.2
  have hne2 : leaveAdjMat ω y w₂ ≠ leaveAdjMat ω z w₂ := (Finset.mem_filter.mp h2).2.2.2
  rcases leaveAdjMat_zero_or_one ω y w₁ with hy1 | hy1 <;>
  rcases leaveAdjMat_zero_or_one ω z w₁ with hz1 | hz1 <;>
  rcases leaveAdjMat_zero_or_one ω y w₂ with hy2 | hy2 <;>
  rcases leaveAdjMat_zero_or_one ω z w₂ with hz2 | hz2 <;>
  simp_all <;> norm_num

/-- For any switch-closed `C`, the exact degree change `d_y - d'_y` equals the sum of
    `A_{yw} - A_{zw}` over active endpoints in `C`. -/
lemma swapComponent_degree_diff_eq_active_sum {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (C : Finset (AugV N q)) (hC : IsSwitchClosed ω y z C) :
    let ω' := swapComponent ω hyz C hC
    ((coloredLeaveGraph ω).degree y : ℝ) - ((coloredLeaveGraph ω').degree y : ℝ) =
      ∑ w ∈ (activeEndpoints ω y z).filter (fun w => Sum.inl w ∈ C),
        (leaveAdjMat ω y w - leaveAdjMat ω z w) ∧
    ((coloredLeaveGraph ω').degree z : ℝ) - ((coloredLeaveGraph ω).degree z : ℝ) =
      ∑ w ∈ (activeEndpoints ω y z).filter (fun w => Sum.inl w ∈ C),
        (leaveAdjMat ω y w - leaveAdjMat ω z w) := by
  classical
  intro ω'
  have ⟨hy, hz⟩ := swapComponent_degree_anchors ω hyz C hC
  dsimp only [ω'] at hy hz ⊢
  have hsum_eq :
      ∑ w ∈ Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C),
        (leaveAdjMat ω y w - leaveAdjMat ω z w) =
      ∑ w ∈ (activeEndpoints ω y z).filter (fun w => Sum.inl w ∈ C),
        (leaveAdjMat ω y w - leaveAdjMat ω z w) := by
    symm
    apply Finset.sum_subset
    · intro w hw
      simp only [activeEndpoints, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw.1.1, hw.1.2.1, hw.2⟩
    · intro w hw hnot
      simp only [activeEndpoints, Finset.mem_filter, Finset.mem_univ, true_and] at hw hnot
      by_cases hne : leaveAdjMat ω y w = leaveAdjMat ω z w
      · linarith
      · exact (hnot ⟨⟨hw.1, hw.2.1, hne⟩, hw.2.2⟩).elim
  refine ⟨?_, by rw [hz, hsum_eq]⟩
  rw [← hsum_eq]
  have hneg : ∑ w ∈ Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C),
      (leaveAdjMat ω y w - leaveAdjMat ω z w) =
    -(∑ w ∈ Finset.univ.filter (fun w : Fin N => w ≠ y ∧ w ≠ z ∧ Sum.inl w ∈ C),
      (leaveAdjMat ω z w - leaveAdjMat ω y w)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro w _; ring
  linarith

/-- For any `ω : ColoredPacking N i q` and `y ≠ z`, `d_y - d_z = 2 * (|posPaths| - |negPaths|)`. -/
theorem degree_diff_eq_two_mul_path_imbalance {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) :
    ((coloredLeaveGraph ω).degree y : ℝ) - ((coloredLeaveGraph ω).degree z : ℝ) =
      2 * ((posPaths ω y z).card : ℝ) - 2 * ((negPaths ω y z).card : ℝ) := by
  classical
  -- First show `d_y - d_z = ∑_{w ∈ activeEndpoints} (A_{yw} - A_{zw})`.
  have h1 : ((coloredLeaveGraph ω).degree y : ℝ) - ((coloredLeaveGraph ω).degree z : ℝ) =
      ∑ w ∈ activeEndpoints ω y z, (leaveAdjMat ω y w - leaveAdjMat ω z w) := by
    rw [← leaveAdjMat_row_sum, ← leaveAdjMat_row_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∑ w : Fin N, (leaveAdjMat ω y w - leaveAdjMat ω z w) =
        ∑ w ∈ ({y, z} : Finset (Fin N)), (leaveAdjMat ω y w - leaveAdjMat ω z w) +
        ∑ w ∈ (Finset.univ \ ({y, z} : Finset (Fin N))), (leaveAdjMat ω y w - leaveAdjMat ω z w) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext w; simp
    rw [hsplit, Finset.sum_pair hyz, leaveAdjMat_diag, leaveAdjMat_diag, leaveAdjMat_symm ω z y]
    have hcancel : (0 - leaveAdjMat ω y z) + (leaveAdjMat ω y z - 0) = 0 := by ring
    rw [hcancel, zero_add]
    symm
    apply Finset.sum_subset
    · intro w hw
      simp only [activeEndpoints, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      push Not; exact ⟨hw.1, hw.2.1⟩
    · intro w hw hnot
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hw
      have heq : leaveAdjMat ω y w = leaveAdjMat ω z w := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1, hw.2, hne⟩)
      linarith
  rw [h1]
  -- Partition `activeEndpoints` across `altPaths`!
  have hpart : activeEndpoints ω y z = (altPaths ω y z).biUnion (pathEndpoints ω y z) := by
    ext w
    simp only [Finset.mem_biUnion, pathEndpoints, Finset.mem_filter]
    constructor
    · intro hw
      obtain ⟨γ, ⟨hγ, hwγ⟩, _⟩ := activeEndpoint_unique_path ω hyz hw
      exact ⟨γ, hγ, (Finset.mem_filter.mp hwγ).1, (Finset.mem_filter.mp hwγ).2⟩
    · rintro ⟨_, _, hw, _⟩; exact hw
  have hdisj : Set.PairwiseDisjoint (altPaths ω y z : Set (Finset (AugV N q)))
      (pathEndpoints ω y z) := by
    intro γ₁ h₁ γ₂ h₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hd := altPaths_disjoint ω hyz h₁ h₂ hne
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
  rw [hpart, Finset.sum_biUnion hdisj]
  -- Split `altPaths` into `oppPaths`, `posPaths`, `negPaths`.
  have hcharge_sum : ∀ γ ∈ altPaths ω y z,
      ∑ w ∈ pathEndpoints ω y z γ, (leaveAdjMat ω y w - leaveAdjMat ω z w) =
        pathCharge ω y z γ := fun _ _ => rfl
  rw [Finset.sum_congr rfl hcharge_sum]
  have hsplit1 : altPaths ω y z = oppPaths ω y z ∪ (posPaths ω y z ∪ negPaths ω y z) := by
    ext γ
    simp only [Finset.mem_union, oppPaths, posPaths, negPaths, Finset.mem_filter]
    constructor
    · intro hγ
      rcases pathCharge_trichotomy ω hyz hγ with h0 | h2 | hm2
      · exact Or.inl ⟨hγ, h0⟩
      · exact Or.inr (Or.inl ⟨hγ, h2⟩)
      · exact Or.inr (Or.inr ⟨hγ, hm2⟩)
    · rintro (⟨hγ, _⟩ | ⟨hγ, _⟩ | ⟨hγ, _⟩) <;> exact hγ
  have hd1 : Disjoint (oppPaths ω y z) (posPaths ω y z ∪ negPaths ω y z) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have h0 := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h
    · linarith [(Finset.mem_filter.mp h).2]
    · linarith [(Finset.mem_filter.mp h).2]
  have hd2 : Disjoint (posPaths ω y z) (negPaths ω y z) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  rw [hsplit1, Finset.sum_union hd1, Finset.sum_union hd2]
  have hs0 : ∑ γ ∈ oppPaths ω y z, pathCharge ω y z γ = 0 :=
    Finset.sum_eq_zero fun γ hγ => (Finset.mem_filter.mp hγ).2
  have hs2 : ∑ γ ∈ posPaths ω y z, pathCharge ω y z γ = 2 * ((posPaths ω y z).card : ℝ) := by
    trans ∑ _γ ∈ posPaths ω y z, (2 : ℝ)
    · exact Finset.sum_congr rfl fun γ hγ => (Finset.mem_filter.mp hγ).2
    · simp [mul_comm]
  have hsm2 : ∑ γ ∈ negPaths ω y z, pathCharge ω y z γ = -2 * ((negPaths ω y z).card : ℝ) := by
    trans ∑ _γ ∈ negPaths ω y z, (-2 : ℝ)
    · exact Finset.sum_congr rfl fun γ hγ => (Finset.mem_filter.mp hγ).2
    · simp [mul_comm]
  rw [hs0, hs2, hsm2]; ring

/-- In `Ω^{reg}_{I,q}(N)`, the number of `+`-oriented and `-`-oriented same-side paths are equal
    (`|posPaths| = |negPaths|`, so total same-side paths is even `2 k'`). -/
theorem coloredRegular_posPaths_eq_negPaths {N I H q : ℕ} (ω : ColoredRegularConfig N I H q)
    {y z : Fin N} (hyz : y ≠ z) :
    (posPaths ω.1 y z).card = (negPaths ω.1 y z).card := by
  have h := degree_diff_eq_two_mul_path_imbalance ω.1 hyz
  rw [coloredRegular_leave_degree ω y, coloredRegular_leave_degree ω z, sub_self] at h
  have hcast : ((posPaths ω.1 y z).card : ℝ) = ((negPaths ω.1 y z).card : ℝ) := by linarith
  exact Nat.cast_injective hcast

/-- Flipping any subset `T ⊆ altPaths ω y z` of alternating paths simultaneously. -/
lemma subset_biUnion_isSwitchClosed {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {T : Finset (Finset (AugV N q))} (hT : T ⊆ altPaths ω y z) :
    IsSwitchClosed ω y z (T.biUnion id) := by
  refine ⟨fun u hu => ?_, fun u hu c u' hs => ?_⟩
  · obtain ⟨γ, hγT, huγ⟩ := Finset.mem_biUnion.mp hu
    exact (altPaths_isSwitchClosed ω hyz (hT hγT)).1 u huγ
  · obtain ⟨γ, hγT, huγ⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨γ, hγT, (altPaths_isSwitchClosed ω hyz (hT hγT)).2 u huγ c u' hs⟩

noncomputable def flipPathSubset {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (T : Finset (Finset (AugV N q))) (hT : T ⊆ altPaths ω y z) :
    ColoredPacking N i q :=
  swapComponent ω hyz (T.biUnion id) (subset_biUnion_isSwitchClosed ω hyz hT)

/-- `flipPathSubset` preserves `activeEndpoints` and `altPaths` identically! -/
lemma flipPathSubset_activeEndpoints {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (T : Finset (Finset (AugV N q))) (hT : T ⊆ altPaths ω y z) :
    activeEndpoints (flipPathSubset ω hyz T hT) y z = activeEndpoints ω y z := by
  classical
  ext w
  simp only [activeEndpoints, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hwy, hwz, hne⟩
    refine ⟨hwy, hwz, ?_⟩
    rw [flipPathSubset, swapComponent_leaveAdjMat, swapComponent_leaveAdjMat] at hne
    simp only [hwy, hwz, hyz, hyz.symm, false_and, true_and, ↓reduceIte] at hne
    split_ifs at hne
    · exact hne.symm
    · exact hne
  · rintro ⟨hwy, hwz, hne⟩
    refine ⟨hwy, hwz, ?_⟩
    rw [flipPathSubset, swapComponent_leaveAdjMat, swapComponent_leaveAdjMat]
    simp only [hwy, hwz, hyz, hyz.symm, false_and, true_and, ↓reduceIte]
    split_ifs
    · exact hne.symm
    · exact hne

lemma flipPathSubset_altPaths {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (T : Finset (Finset (AugV N q))) (hT : T ⊆ altPaths ω y z) :
    altPaths (flipPathSubset ω hyz T hT) y z = altPaths ω y z := by
  classical
  unfold altPaths
  rw [flipPathSubset_activeEndpoints]
  apply Finset.image_congr
  intro w hw
  have hdeg := (pairDeg_eq_one_iff_active ω hyz (Sum.inl w)).mpr ⟨w, hw, rfl⟩
  exact swapComponent_pathVerts_eq ω hyz (T.biUnion id) (subset_biUnion_isSwitchClosed ω hyz hT)
    (Sum.inl w) hdeg

/-- Exact charge transformation under `flipPathSubset`: negates charge on `γ ∈ T`, fixes it on `γ ∉ T`. -/
lemma flipPathSubset_pathCharge {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) (T : Finset (Finset (AugV N q))) (hT : T ⊆ altPaths ω y z)
    {γ : Finset (AugV N q)} (hγ : γ ∈ altPaths ω y z) :
    pathCharge (flipPathSubset ω hyz T hT) y z γ =
      if γ ∈ T then -pathCharge ω y z γ else pathCharge ω y z γ := by
  classical
  unfold pathCharge pathEndpoints
  rw [flipPathSubset_activeEndpoints]
  by_cases hγT : γ ∈ T
  · simp only [hγT, ↓reduceIte]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_act, hwγ⟩
    rcases Finset.mem_filter.mp hw_act with ⟨_, hwy, hwz, _⟩
    have hw_bi : Sum.inl w ∈ T.biUnion id := Finset.mem_biUnion.mpr ⟨γ, hγT, hwγ⟩
    rw [flipPathSubset, swapComponent_leaveAdjMat, swapComponent_leaveAdjMat]
    simp [hwy, hwz, hyz.symm, hw_bi]
  · simp only [hγT, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_act, hwγ⟩
    rcases Finset.mem_filter.mp hw_act with ⟨_, hwy, hwz, _⟩
    have hw_notbi : Sum.inl w ∉ T.biUnion id := by
      intro hmem
      obtain ⟨γ', hγ'T, hwγ'⟩ := Finset.mem_biUnion.mp hmem
      have hne : γ ≠ γ' := fun heq => hγT (heq ▸ hγ'T)
      exact Finset.disjoint_left.mp (altPaths_disjoint ω hyz hγ (hT hγ'T) hne) hwγ hwγ'
    rw [flipPathSubset, swapComponent_leaveAdjMat, swapComponent_leaveAdjMat]
    simp [hwy, hwz, hyz, hyz.symm, hw_notbi]

/-- `flipPathSubset` is injective on `Powerset (altPaths ω y z)` (Lemma A.1(v), part 1):
    distinct subsets `T₁ ≠ T₂` produce distinct leave matrices! -/
theorem flipPathSubset_injective {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {T₁ T₂ : Finset (Finset (AugV N q))}
    (h1 : T₁ ⊆ altPaths ω y z) (h2 : T₂ ⊆ altPaths ω y z)
    (heq : flipPathSubset ω hyz T₁ h1 = flipPathSubset ω hyz T₂ h2) :
    T₁ = T₂ := by
  ext γ
  by_contra hiff
  have hxor : (γ ∈ T₁ ∧ γ ∉ T₂) ∨ (γ ∈ T₂ ∧ γ ∉ T₁) := by tauto
  have hγ : γ ∈ altPaths ω y z := by
    rcases hxor with ⟨h, _⟩ | ⟨h, _⟩
    · exact h1 h
    · exact h2 h
  have hcard := pathEndpoints_card_eq_two ω hyz hγ
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (pathEndpoints ω y z γ).card)
  rcases Finset.mem_filter.mp hw with ⟨hw_act, hwγ⟩
  rcases Finset.mem_filter.mp hw_act with ⟨_, hwy, hwz, hneA⟩
  have hAeq : leaveAdjMat (flipPathSubset ω hyz T₁ h1) y w =
      leaveAdjMat (flipPathSubset ω hyz T₂ h2) y w := congrFun (congrFun (congrArg leaveAdjMat heq) y) w
  rw [flipPathSubset, flipPathSubset, swapComponent_leaveAdjMat, swapComponent_leaveAdjMat] at hAeq
  simp only [hwy, hwz, hyz, false_and, true_and] at hAeq
  have hmem_iff : ∀ T (hT : T ⊆ altPaths ω y z), Sum.inl w ∈ T.biUnion id ↔ γ ∈ T := by
    intro T hT
    constructor
    · intro hm
      obtain ⟨γ', hγ'T, hwγ'⟩ := Finset.mem_biUnion.mp hm
      by_cases he : γ = γ'
      · exact he ▸ hγ'T
      · exact (Finset.disjoint_left.mp (altPaths_disjoint ω hyz hγ (hT hγ'T) he) hwγ hwγ').elim
    · intro hm; exact Finset.mem_biUnion.mpr ⟨γ, hm, hwγ⟩
  simp only [hmem_iff T₁ h1, hmem_iff T₂ h2] at hAeq
  rcases hxor with ⟨h1m, h2m⟩ | ⟨h2m, h1m⟩
  · simp [h1m, h2m, hwy, hwz] at hAeq; exact hneA hAeq.symm
  · simp [h1m, h2m, hwy, hwz] at hAeq; exact hneA hAeq

/-- Exact regularity criterion for `flipPathSubset` (Lemma A.1(v), part 2):
    when `ω ∈ Ω^{reg}_{I,q}(N)`, `flipPathSubset ω hyz T hT` preserves `H`-regularity of the
    uncolored leave iff `|T ∩ posPaths| = |T ∩ negPaths|`! -/
theorem flipPathSubset_preserves_regular_iff {N I H q : ℕ} (ω : ColoredRegularConfig N I H q)
    {y z : Fin N} (hyz : y ≠ z) {T : Finset (Finset (AugV N q))} (hT : T ⊆ altPaths ω.1 y z) :
    (∀ v : Fin N, (leaveGraph N (flipPathSubset ω.1 hyz T hT).P.1).degree v = H) ↔
      (T ∩ posPaths ω.1 y z).card = (T ∩ negPaths ω.1 y z).card := by
  classical
  set ω' := flipPathSubset ω.1 hyz T hT
  have hdeg_iff : (∀ v : Fin N, (leaveGraph N ω'.P.1).degree v = H) ↔
      (coloredLeaveGraph ω').degree y = (coloredLeaveGraph ω.1).degree y := by
    constructor
    · intro hreg
      have h1 := coloredLeave_degree_eq ω' y
      have h2 := coloredLeave_degree_eq ω.1 y
      rw [hreg y] at h1; rw [ω.2 y] at h2; omega
    · intro hy_eq v
      have h1 := coloredLeave_degree_eq ω' v
      have h2 := coloredLeave_degree_eq ω.1 v
      rw [ω.2 v] at h2
      by_cases hvy : v = y
      · rcases hvy.symm with rfl; omega
      · by_cases hvz : v = z
        · rcases hvz.symm with rfl
          have ⟨hdy, hdz⟩ := swapComponent_degree_diff_eq_active_sum ω.1 hyz (T.biUnion id)
            (subset_biUnion_isSwitchClosed ω.1 hyz hT)
          change ((coloredLeaveGraph ω.1).degree y : ℝ) - ((coloredLeaveGraph ω').degree y : ℝ) = _ at hdy
          change ((coloredLeaveGraph ω').degree z : ℝ) - ((coloredLeaveGraph ω.1).degree z : ℝ) = _ at hdz
          have hdy0 : ((coloredLeaveGraph ω.1).degree y : ℝ) - ((coloredLeaveGraph ω').degree y : ℝ) = 0 := by
            rw [hy_eq]; ring
          have hdz0 : ((coloredLeaveGraph ω').degree z : ℝ) = ((coloredLeaveGraph ω.1).degree z : ℝ) := by
            linarith
          have hz_eq : (coloredLeaveGraph ω').degree z = (coloredLeaveGraph ω.1).degree z :=
            Nat.cast_injective hdz0
          omega
        · have hv_eq : (coloredLeaveGraph ω').degree v = (coloredLeaveGraph ω.1).degree v :=
            swapComponent_degree_off_anchors ω.1 hyz (T.biUnion id)
              (subset_biUnion_isSwitchClosed ω.1 hyz hT) hvy hvz
          omega
  rw [hdeg_iff]
  have ⟨hdy, _⟩ := swapComponent_degree_diff_eq_active_sum ω.1 hyz (T.biUnion id)
    (subset_biUnion_isSwitchClosed ω.1 hyz hT)
  change ((coloredLeaveGraph ω.1).degree y : ℝ) - ((coloredLeaveGraph ω').degree y : ℝ) = _ at hdy
  -- Express the sum over active endpoints in `T.biUnion id` as `∑_{γ ∈ T} pathCharge ω.1 y z γ`!
  have hfilt : (activeEndpoints ω.1 y z).filter (fun w => Sum.inl w ∈ T.biUnion id) =
      T.biUnion (pathEndpoints ω.1 y z) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, pathEndpoints]
    constructor
    · rintro ⟨hw, γ, hγT, hwγ⟩; exact ⟨γ, hγT, hw, hwγ⟩
    · rintro ⟨γ, hγT, hw, hwγ⟩; exact ⟨hw, γ, hγT, hwγ⟩
  have hdisj : Set.PairwiseDisjoint (T : Set (Finset (AugV N q))) (pathEndpoints ω.1 y z) := by
    intro γ₁ h₁ γ₂ h₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact Finset.disjoint_left.mp (altPaths_disjoint ω.1 hyz (hT h₁) (hT h₂) hne)
      (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
  rw [hfilt, Finset.sum_biUnion hdisj] at hdy
  have hT_split : T = (T ∩ oppPaths ω.1 y z) ∪ ((T ∩ posPaths ω.1 y z) ∪ (T ∩ negPaths ω.1 y z)) := by
    ext γ
    simp only [Finset.mem_union, Finset.mem_inter, oppPaths, posPaths, negPaths, Finset.mem_filter]
    constructor
    · intro hγT
      rcases pathCharge_trichotomy ω.1 hyz (hT hγT) with h0 | h2 | hm2
      · exact Or.inl ⟨hγT, hT hγT, h0⟩
      · exact Or.inr (Or.inl ⟨hγT, hT hγT, h2⟩)
      · exact Or.inr (Or.inr ⟨hγT, hT hγT, hm2⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint (T ∩ oppPaths ω.1 y z) ((T ∩ posPaths ω.1 y z) ∪ (T ∩ negPaths ω.1 y z)) := by
    rw [Finset.disjoint_left]; intro γ h1 h2
    have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    rcases Finset.mem_union.mp h2 with h | h
    · linarith [(Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2]
    · linarith [(Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2]
  have hd2 : Disjoint (T ∩ posPaths ω.1 y z) (T ∩ negPaths ω.1 y z) := by
    rw [Finset.disjoint_left]; intro γ h1 h2
    linarith [(Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2,
              (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2]
  have hcharge_T : ∑ γ ∈ T, ∑ w ∈ pathEndpoints ω.1 y z γ, (leaveAdjMat ω.1 y w - leaveAdjMat ω.1 z w) =
      2 * ((T ∩ posPaths ω.1 y z).card : ℝ) - 2 * ((T ∩ negPaths ω.1 y z).card : ℝ) := by
    conv_lhs => rw [hT_split]
    rw [Finset.sum_union hd1, Finset.sum_union hd2]
    have hs0 : ∑ γ ∈ T ∩ oppPaths ω.1 y z, pathCharge ω.1 y z γ = 0 :=
      Finset.sum_eq_zero fun γ h => (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
    have hs2 : ∑ γ ∈ T ∩ posPaths ω.1 y z, pathCharge ω.1 y z γ = 2 * ((T ∩ posPaths ω.1 y z).card : ℝ) := by
      trans ∑ _γ ∈ T ∩ posPaths ω.1 y z, (2 : ℝ)
      · exact Finset.sum_congr rfl fun γ h => (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
      · simp [mul_comm]
    have hsm2 : ∑ γ ∈ T ∩ negPaths ω.1 y z, pathCharge ω.1 y z γ = -2 * ((T ∩ negPaths ω.1 y z).card : ℝ) := by
      trans ∑ _γ ∈ T ∩ negPaths ω.1 y z, (-2 : ℝ)
      · exact Finset.sum_congr rfl fun γ h => (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
      · simp [mul_comm]
    change (∑ γ ∈ T ∩ oppPaths ω.1 y z, pathCharge ω.1 y z γ) +
      ((∑ γ ∈ T ∩ posPaths ω.1 y z, pathCharge ω.1 y z γ) +
       (∑ γ ∈ T ∩ negPaths ω.1 y z, pathCharge ω.1 y z γ)) = _
    rw [hs0, hs2, hsm2]; ring
  rw [hcharge_T] at hdy
  constructor
  · intro heq
    have h0 : ((coloredLeaveGraph ω.1).degree y : ℝ) - ((coloredLeaveGraph ω').degree y : ℝ) = 0 := by
      rw [heq]; ring
    have hcast : ((T ∩ posPaths ω.1 y z).card : ℝ) = ((T ∩ negPaths ω.1 y z).card : ℝ) := by linarith
    exact Nat.cast_injective hcast
  · intro heq
    have h0 : ((coloredLeaveGraph ω.1).degree y : ℝ) = ((coloredLeaveGraph ω').degree y : ℝ) := by
      rw [heq] at hdy; linarith
    exact (Nat.cast_injective h0).symm

/-! ### Part 3: Lemma A.2 (`lem:app-regular-rates`) — Reversible Move List & Rate-1 Conservation -/

/-- An abstract reversible anchor-switch move system on a finite configuration space `Ω` with
    leave adjacency matrix `A : Ω → Fin N → Fin N → ℝ` (unifying `Ω_i(N)` and `Ω^{reg}_{I,q}(N)`). -/
structure ReversibleSwitchSystem (N : ℕ) (Ω : Type*) [Fintype Ω] where
  A : Ω → Fin N → Fin N → ℝ
  A_symm : ∀ ω u v, A ω u v = A ω v u
  A_diag : ∀ ω u, A ω u u = 0
  A_zero_one : ∀ ω u v, A ω u v = 0 ∨ A ω u v = 1
  /-- Total edge density `p` (`∑_{u, v} A ω u v = N * (N - 1) * p` deterministically). -/
  p : ℝ
  p_nonneg : 0 ≤ p
  sum_A_eq : ∀ ω, ∑ u : Fin N, ∑ v : Fin N, A ω u v = (N : ℝ) * ((N : ℝ) - 1) * p
  /-- Finite index type of moves at each ordered pair `y < z`. -/
  MoveIdx : Type*
  [fintypeMoveIdx : Fintype MoveIdx]
  /-- Move rate `r_φ(ω) ≥ 0` at pair `(y, z)` (`y < z`). -/
  rate : Ω → (y z : Fin N) → y < z → MoveIdx → ℝ
  rate_nonneg : ∀ ω y z hyz m, 0 ≤ rate ω y z hyz m
  /-- Target state `φ(ω)`. -/
  target : Ω → (y z : Fin N) → y < z → MoveIdx → Ω
  /-- Flipped active endpoint set `W(φ) ⊆ [N] \ {y, z}` of size `≤ 4`. -/
  flipped : Ω → (y z : Fin N) → y < z → MoveIdx → Finset (Fin N)
  flipped_card_le : ∀ ω y z hyz m, 0 < rate ω y z hyz m → (flipped ω y z hyz m).card ≤ 4
  flipped_active : ∀ ω y z hyz m, 0 < rate ω y z hyz m → ∀ w ∈ flipped ω y z hyz m,
    w ≠ y ∧ w ≠ z ∧ A ω y w ≠ A ω z w
  /-- Effect of move `m` on `A`: toggles solely `{y, w} ↔ {z, w}` for `w ∈ flipped`. -/
  target_A : ∀ ω y z hyz m, 0 < rate ω y z hyz m → ∀ a b : Fin N,
    A (target ω y z hyz m) a b =
      if a = y ∧ b ∈ flipped ω y z hyz m then A ω z b
      else if b = y ∧ a ∈ flipped ω y z hyz m then A ω z a
      else if a = z ∧ b ∈ flipped ω y z hyz m then A ω y b
      else if b = z ∧ a ∈ flipped ω y z hyz m then A ω y a
      else A ω a b
  /-- Exact reversibility at each pair `(y, z)` (`y < z`):
      `∑_ω ∑_m r_m(ω) Φ(ω, φ_m(ω)) = ∑_ω ∑_m r_m(ω) Φ(φ_m(ω), ω)`. -/
  reversible : ∀ (y z : Fin N) (hyz : y < z) (Φ : Ω → Ω → ℝ),
    ∑ ω : Ω, ∑ m : MoveIdx, rate ω y z hyz m * Φ ω (target ω y z hyz m) =
      ∑ ω : Ω, ∑ m : MoveIdx, rate ω y z hyz m * Φ (target ω y z hyz m) ω
  /-- Exact rate-1 endpoint conservation (Lemma A.2(iii)):
      for every active `w ∉ {y, z}` with `A_{yw} ≠ A_{zw}`, total rate over moves flipping `w` is `1`. -/
  rate_one_endpoint : ∀ ω (y z : Fin N) (hyz : y < z) (w : Fin N),
    w ≠ y → w ≠ z → A ω y w ≠ A ω z w →
    ∑ m : MoveIdx, (if w ∈ flipped ω y z hyz m then rate ω y z hyz m else 0) = 1

attribute [instance] ReversibleSwitchSystem.fintypeMoveIdx

/-- Helper: toggling a single path `γ ∈ altPaths ω y z` (used in `Ω_i(N)` and for opposite-end
    paths in `Ω^{reg}_{I,q}(N)`). -/
lemma flipSinglePath_mem_altPaths {N i q : ℕ} (ω : ColoredPacking N i q) {y z : Fin N}
    (hyz : y ≠ z) {γ : Finset (AugV N q)} (hγ : γ ∈ altPaths ω y z) :
    γ ∈ altPaths (swapComponent ω hyz γ (altPaths_isSwitchClosed ω hyz hγ)) y z := by
  have hT : ({γ} : Finset (Finset (AugV N q))) ⊆ altPaths ω y z := Finset.singleton_subset_iff.mpr hγ
  have hbi : ({γ} : Finset (Finset (AugV N q))).biUnion id = γ := by simp
  have heq : swapComponent ω hyz γ (altPaths_isSwitchClosed ω hyz hγ) =
      flipPathSubset ω hyz {γ} hT := by
    unfold flipPathSubset; congr 1; exact hbi.symm
  rw [heq, flipPathSubset_altPaths]
  exact hγ

/-- **Lemma A.2 (Ordinary packing law `Ω_i(N)`):** Instantiation of `ReversibleSwitchSystem` on
    `PackingLevel N i` (with `q = 0`, every alternating path `γ` flipped at rate `1`, modifying
    at most `2` active endpoints = `4` unordered entries of `A`). -/
noncomputable def ordinarySwitchSystem (N i : ℕ) (hN : 2 ≤ N)
    (_hi : 6 * i ≤ N * (N - 1)) :
    ReversibleSwitchSystem N (PackingLevel N i) := by
  classical
  let toCol : PackingLevel N i → ColoredPacking N i 0 := (packingLevelEquivColoredZero N i).toFun
  let pVal : ℝ := ((N * (N - 1) - 6 * i : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))
  have hp_nonneg : 0 ≤ pVal := by
    dsimp only [pVal]
    have hN1 : (0 : ℝ) < (N : ℝ) := by positivity
    have hN2 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    positivity
  let moveRate : PackingLevel N i → (y z : Fin N) → y < z → Finset (AugV N 0) → ℝ :=
    fun P y z _ γ => if γ ∈ altPaths (toCol P) y z then 1 else 0
  let moveTarget : PackingLevel N i → (y z : Fin N) → y < z → Finset (AugV N 0) → PackingLevel N i :=
    fun P y z hyz γ =>
      if hγ : γ ∈ altPaths (toCol P) y z then
        (swapComponent (toCol P) (ne_of_lt hyz) γ (altPaths_isSwitchClosed (toCol P) (ne_of_lt hyz) hγ)).P
      else P
  let moveFlipped : PackingLevel N i → (y z : Fin N) → y < z → Finset (AugV N 0) → Finset (Fin N) :=
    fun P y z _ γ => if γ ∈ altPaths (toCol P) y z then pathEndpoints (toCol P) y z γ else ∅
  refine
    { A := fun P => leaveAdjMat (toCol P)
      A_symm := fun P u v => leaveAdjMat_symm (toCol P) u v
      A_diag := fun P u => leaveAdjMat_diag (toCol P) u
      A_zero_one := fun P u v => leaveAdjMat_zero_or_one (toCol P) u v
      p := pVal
      p_nonneg := hp_nonneg
      sum_A_eq := fun P => by
        rw [coloredLeave_sum_entries (toCol P)]
        simp only [Nat.mul_zero, Nat.sub_zero, pVal]
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hN0 : (N : ℝ) ≠ 0 := by linarith
        have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hN0, hN1]
      MoveIdx := Finset (AugV N 0)
      rate := moveRate
      rate_nonneg := fun P y z hyz γ => by dsimp only [moveRate]; split_ifs <;> norm_num
      target := moveTarget
      flipped := moveFlipped
      flipped_card_le := fun P y z hyz γ hr => by
        dsimp only [moveRate, moveFlipped] at hr ⊢
        by_cases hγ : γ ∈ altPaths (toCol P) y z
        · simp only [hγ, ↓reduceIte]
          rw [pathEndpoints_card_eq_two (toCol P) (ne_of_lt hyz) hγ]; omega
        · simp only [hγ, ↓reduceIte] at hr; linarith
      flipped_active := fun P y z hyz γ hr w hw => by
        dsimp only [moveRate, moveFlipped] at hr hw
        by_cases hγ : γ ∈ altPaths (toCol P) y z
        · simp only [hγ, ↓reduceIte] at hw
          have hact := (Finset.mem_filter.mp hw).1
          exact (Finset.mem_filter.mp hact).2
        · simp only [hγ, ↓reduceIte] at hr; linarith
      target_A := fun P y z hyz γ hr a b => by
        dsimp only [moveRate, moveTarget, moveFlipped] at hr ⊢
        by_cases hγ : γ ∈ altPaths (toCol P) y z
        · simp only [hγ, ↓reduceDIte, ↓reduceIte]
          set ω' := swapComponent (toCol P) (ne_of_lt hyz) γ
            (altPaths_isSwitchClosed (toCol P) (ne_of_lt hyz) hγ)
          have htoCol : toCol ω'.P = ω' := (packingLevelEquivColoredZero N i).right_inv ω'
          rw [htoCol, swapComponent_leaveAdjMat]
          have hne_yz : y ≠ z := ne_of_lt hyz
          have heq_mem : ∀ w : Fin N, w ≠ y → w ≠ z →
              (if Sum.inl w ∈ γ then leaveAdjMat (toCol P) z w else leaveAdjMat (toCol P) y w) =
              (if w ∈ pathEndpoints (toCol P) y z γ then leaveAdjMat (toCol P) z w else leaveAdjMat (toCol P) y w) := by
            intro w hwy hwz
            by_cases hA : leaveAdjMat (toCol P) y w = leaveAdjMat (toCol P) z w
            · rw [hA]; split_ifs <;> rfl
            · have hiff : w ∈ pathEndpoints (toCol P) y z γ ↔ Sum.inl w ∈ γ := by
                simp [pathEndpoints, activeEndpoints, hwy, hwz, hA]
              simp only [hiff]
          have heq_mem' : ∀ w : Fin N, w ≠ y → w ≠ z →
              (if Sum.inl w ∈ γ then leaveAdjMat (toCol P) y w else leaveAdjMat (toCol P) z w) =
              (if w ∈ pathEndpoints (toCol P) y z γ then leaveAdjMat (toCol P) y w else leaveAdjMat (toCol P) z w) := by
            intro w hwy hwz
            by_cases hA : leaveAdjMat (toCol P) y w = leaveAdjMat (toCol P) z w
            · rw [hA]; split_ifs <;> rfl
            · have hiff : w ∈ pathEndpoints (toCol P) y z γ ↔ Sum.inl w ∈ γ := by
                simp [pathEndpoints, activeEndpoints, hwy, hwz, hA]
              simp only [hiff]
          have hnot_y : y ∉ pathEndpoints (toCol P) y z γ := by simp [pathEndpoints, activeEndpoints]
          have hnot_z : z ∉ pathEndpoints (toCol P) y z γ := by simp [pathEndpoints, activeEndpoints]
          by_cases hay : a = y
          · rcases hay.symm with rfl
            by_cases hby : b = y
            · rcases hby.symm with rfl; simp [hnot_y]
            · by_cases hbz : b = z
              · rcases hbz.symm with rfl; simp [hnot_y, hnot_z, hne_yz]
              · simp [hby, hbz, hne_yz, hnot_y]
                exact heq_mem b hby hbz
          · by_cases haz : a = z
            · rcases haz.symm with rfl
              by_cases hby : b = y
              · rcases hby.symm with rfl; simp [hnot_y, hnot_z, hne_yz.symm, leaveAdjMat_symm]
              · by_cases hbz : b = z
                · rcases hbz.symm with rfl; simp [hnot_z, hne_yz.symm]
                · simp [hby, hbz, hne_yz.symm, hnot_z]
                  exact heq_mem' b hby hbz
            · by_cases hby : b = y
              · rcases hby.symm with rfl
                simp [hay, haz, hne_yz, hnot_y]
                rw [leaveAdjMat_symm (toCol P) a y]
                exact heq_mem a hay haz
              · by_cases hbz : b = z
                · rcases hbz.symm with rfl
                  simp [hay, haz, hne_yz.symm, hnot_z]
                  rw [leaveAdjMat_symm (toCol P) a z]
                  exact heq_mem' a hay haz
                · simp [hay, haz, hby, hbz]
        · simp only [hγ, ↓reduceIte] at hr; linarith
      reversible := fun y z hyz Φ => by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro γ _
        let inv : PackingLevel N i → PackingLevel N i := fun P => moveTarget P y z hyz γ
        have hinv : ∀ P, inv (inv P) = P := fun P => by
          dsimp only [inv, moveTarget]
          by_cases hγ : γ ∈ altPaths (toCol P) y z
          · simp only [hγ, ↓reduceDIte]
            set ω' := swapComponent (toCol P) (ne_of_lt hyz) γ
              (altPaths_isSwitchClosed (toCol P) (ne_of_lt hyz) hγ)
            have htoCol : toCol ω'.P = ω' := (packingLevelEquivColoredZero N i).right_inv ω'
            have hγ' : γ ∈ altPaths (toCol ω'.P) y z := by
              rw [htoCol]; exact flipSinglePath_mem_altPaths (toCol P) (ne_of_lt hyz) hγ
            rw [dite_eq_left_of_eq_true (eq_true hγ')]
            have hswap_back : swapComponent (toCol ω'.P) (ne_of_lt hyz) γ
                (altPaths_isSwitchClosed (toCol ω'.P) (ne_of_lt hyz) hγ') = toCol P := by
              have : swapComponent ω' (ne_of_lt hyz) γ
                  (swapComponent_isSwitchClosed (toCol P) (ne_of_lt hyz) γ
                    (altPaths_isSwitchClosed (toCol P) (ne_of_lt hyz) hγ)) = toCol P :=
                swapComponent_involutive (toCol P) (ne_of_lt hyz) γ
                  (altPaths_isSwitchClosed (toCol P) (ne_of_lt hyz) hγ)
              convert this using 2
            exact congrArg ColoredPacking.P hswap_back
          · simp only [hγ, ↓reduceDIte]
        have hrate : ∀ P, moveRate (inv P) y z hyz γ = moveRate P y z hyz γ := fun P => by
          dsimp only [inv, moveTarget, moveRate]
          by_cases hγ : γ ∈ altPaths (toCol P) y z
          · simp only [hγ, ↓reduceDIte, ↓reduceIte]
            set ω' := swapComponent (toCol P) (ne_of_lt hyz) γ
              (altPaths_isSwitchClosed (toCol P) (ne_of_lt hyz) hγ)
            have htoCol : toCol ω'.P = ω' := (packingLevelEquivColoredZero N i).right_inv ω'
            have hγ' : γ ∈ altPaths (toCol ω'.P) y z := by
              rw [htoCol]; exact flipSinglePath_mem_altPaths (toCol P) (ne_of_lt hyz) hγ
            simp only [hγ', ↓reduceIte]
          · simp only [hγ, ↓reduceDIte, ↓reduceIte]
        let heq_perm : Equiv.Perm (PackingLevel N i) :=
          { toFun := inv, invFun := inv, left_inv := hinv, right_inv := hinv }
        rw [← Equiv.sum_comp heq_perm]
        apply Finset.sum_congr rfl
        intro P _
        dsimp only [heq_perm, Equiv.coe_fn_mk]
        change moveRate (inv P) y z hyz γ * Φ (inv P) (inv (inv P)) =
          moveRate P y z hyz γ * Φ (inv P) P
        rw [hrate P, hinv P]
      rate_one_endpoint := fun P y z hyz w hwy hwz hneA => by
        have hw : w ∈ activeEndpoints (toCol P) y z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hwz, hneA⟩
        obtain ⟨γ₀, ⟨hγ₀, hwγ₀⟩, huniq⟩ := activeEndpoint_unique_path (toCol P) (ne_of_lt hyz) hw
        rw [Finset.sum_eq_single γ₀]
        · dsimp only [moveFlipped, moveRate]
          simp only [hγ₀, hwγ₀, ↓reduceIte]
        · intro γ _ hne
          dsimp only [moveFlipped, moveRate]
          by_cases hγ : γ ∈ altPaths (toCol P) y z
          · simp only [hγ, ↓reduceIte]
            by_cases hwm : w ∈ pathEndpoints (toCol P) y z γ
            · exact (hne (huniq γ ⟨hγ, hwm⟩)).elim
            · simp only [hwm, ↓reduceIte]
          · simp only [hγ, ↓reduceIte, Finset.notMem_empty]
        · intro h; exact (h (Finset.mem_univ _)).elim }

/-- **Lemma A.2 (Colored regular-leave law `Ω^{reg}_{I,q}(N)`):** Instantiation of
    `ReversibleSwitchSystem` on `ColoredRegularConfig N I H q` (opposite-end paths at rate `1`,
    ordered `(+, -)` same-side path pairs at rate `1 / k'`, modifying at most `4` active endpoints
    = `8` unordered entries of `A`, with exact rate-1 endpoint conservation). -/
noncomputable def regularSwitchSystem (N I H q : ℕ) (hN : 2 ≤ N)
    (_hqH : q ≤ H) :
    ReversibleSwitchSystem N (ColoredRegularConfig N I H q) := by
  classical
  let pVal : ℝ := ((H - q : ℕ) : ℝ) / ((N : ℝ) - 1)
  have hp_nonneg : 0 ≤ pVal := by
    dsimp only [pVal]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  -- Move index: `Sum.inl γ` for single opposite-end path; `Sum.inr (γ₁, γ₂)` for ordered pair `(+, -)`
  -- (indexed so reversing `(γ₁, γ₂)` is `(γ₂, γ₁)`, which is a rate-preserving involution!).
  let MIdx := Finset (AugV N q) ⊕ (Finset (AugV N q) × Finset (AugV N q))
  let moveRate : ColoredRegularConfig N I H q → (y z : Fin N) → y < z → MIdx → ℝ :=
    fun ω y z _ m =>
      match m with
      | Sum.inl γ => if γ ∈ oppPaths ω.1 y z then 1 else 0
      | Sum.inr (γ₁, γ₂) =>
        if γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z then
          1 / ((posPaths ω.1 y z).card : ℝ)
        else 0
  let moveTarget : ColoredRegularConfig N I H q → (y z : Fin N) → y < z → MIdx →
      ColoredRegularConfig N I H q :=
    fun ω y z hyz m =>
      match m with
      | Sum.inl γ =>
        if hγ : γ ∈ oppPaths ω.1 y z then
          have hT : ({γ} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z :=
            Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hγ).1
          have hreg : ∀ v : Fin N,
              (leaveGraph N (flipPathSubset ω.1 (ne_of_lt hyz) {γ} hT).P.1).degree v = H := by
            rw [flipPathSubset_preserves_regular_iff ω (ne_of_lt hyz) hT]
            have h0 := (Finset.mem_filter.mp hγ).2
            have hp0 : ({γ} ∩ posPaths ω.1 y z) = ∅ := by
              ext x; simp only [Finset.mem_inter, Finset.mem_singleton, posPaths, Finset.mem_filter,
                Finset.notMem_empty, iff_false]
              rintro ⟨rfl, _, h2⟩; linarith
            have hn0 : ({γ} ∩ negPaths ω.1 y z) = ∅ := by
              ext x; simp only [Finset.mem_inter, Finset.mem_singleton, negPaths, Finset.mem_filter,
                Finset.notMem_empty, iff_false]
              rintro ⟨rfl, _, hm2⟩; linarith
            rw [hp0, hn0]
          ⟨flipPathSubset ω.1 (ne_of_lt hyz) {γ} hT, hreg⟩
        else ω
      | Sum.inr (γ₁, γ₂) =>
        if h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z then
          have hT : ({γ₁, γ₂} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (Finset.mem_filter.mp h12.1).1
            · exact (Finset.mem_filter.mp h12.2).1
          have hreg : ∀ v : Fin N,
              (leaveGraph N (flipPathSubset ω.1 (ne_of_lt hyz) {γ₁, γ₂} hT).P.1).degree v = H := by
            rw [flipPathSubset_preserves_regular_iff ω (ne_of_lt hyz) hT]
            have hp1 : ({γ₁, γ₂} ∩ posPaths ω.1 y z) = {γ₁} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                posPaths, Finset.mem_filter]
              constructor
              · rintro ⟨(rfl | rfl), _, hx2⟩
                · rfl
                · linarith [(Finset.mem_filter.mp h12.2).2]
              · rintro rfl; exact ⟨Or.inl rfl, Finset.mem_filter.mp h12.1⟩
            have hn1 : ({γ₁, γ₂} ∩ negPaths ω.1 y z) = {γ₂} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                negPaths, Finset.mem_filter]
              constructor
              · rintro ⟨(rfl | rfl), _, hxm2⟩
                · linarith [(Finset.mem_filter.mp h12.1).2]
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, Finset.mem_filter.mp h12.2⟩
            rw [hp1, hn1, Finset.card_singleton, Finset.card_singleton]
          ⟨flipPathSubset ω.1 (ne_of_lt hyz) {γ₁, γ₂} hT, hreg⟩
        else ω
  let moveFlipped : ColoredRegularConfig N I H q → (y z : Fin N) → y < z → MIdx → Finset (Fin N) :=
    fun ω y z _ m =>
      match m with
      | Sum.inl γ => if γ ∈ oppPaths ω.1 y z then pathEndpoints ω.1 y z γ else ∅
      | Sum.inr (γ₁, γ₂) =>
        if γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z then
          pathEndpoints ω.1 y z γ₁ ∪ pathEndpoints ω.1 y z γ₂
        else ∅
  -- Helper: `target_A` for any `flipPathSubset ω.1 hyz T hT`.
  have hflip_A : ∀ (ω : ColoredRegularConfig N I H q) (y z : Fin N) (hyz : y < z)
      (T : Finset (Finset (AugV N q))) (hT : T ⊆ altPaths ω.1 y z) (a b : Fin N),
      leaveAdjMat (flipPathSubset ω.1 (ne_of_lt hyz) T hT) a b =
        if a = y ∧ b ∈ T.biUnion (pathEndpoints ω.1 y z) then leaveAdjMat ω.1 z b
        else if b = y ∧ a ∈ T.biUnion (pathEndpoints ω.1 y z) then leaveAdjMat ω.1 z a
        else if a = z ∧ b ∈ T.biUnion (pathEndpoints ω.1 y z) then leaveAdjMat ω.1 y b
        else if b = z ∧ a ∈ T.biUnion (pathEndpoints ω.1 y z) then leaveAdjMat ω.1 y a
        else leaveAdjMat ω.1 a b := by
    intro ω y z hyz T hT a b
    have hne_yz : y ≠ z := ne_of_lt hyz
    rw [flipPathSubset, swapComponent_leaveAdjMat]
    have hnot_y : y ∉ T.biUnion (pathEndpoints ω.1 y z) := by
      simp [Finset.mem_biUnion, pathEndpoints, activeEndpoints]
    have hnot_z : z ∉ T.biUnion (pathEndpoints ω.1 y z) := by
      simp [Finset.mem_biUnion, pathEndpoints, activeEndpoints]
    have hmem_iff : ∀ w : Fin N, w ≠ y → w ≠ z → leaveAdjMat ω.1 y w ≠ leaveAdjMat ω.1 z w →
        (Sum.inl w ∈ T.biUnion id ↔ w ∈ T.biUnion (pathEndpoints ω.1 y z)) := by
      intro w hwy hwz hneA
      simp [Finset.mem_biUnion, pathEndpoints, activeEndpoints, hwy, hwz, hneA]
    by_cases hay : a = y
    · rcases hay.symm with rfl
      by_cases hby : b = y
      · rcases hby.symm with rfl; simp [hnot_y]
      · by_cases hbz : b = z
        · rcases hbz.symm with rfl; simp [hnot_y, hnot_z, hne_yz]
        · simp only [ne_eq, hby, hbz, hne_yz, hnot_y, not_false_eq_true, not_true_eq_false,
            false_and, true_and, and_false, ↓reduceIte]
          by_cases hA : leaveAdjMat ω.1 y b = leaveAdjMat ω.1 z b
          · rw [hA]; split_ifs <;> rfl
          · simp only [hmem_iff b hby hbz hA]
    · by_cases haz : a = z
      · rcases haz.symm with rfl
        by_cases hby : b = y
        · rcases hby.symm with rfl; simp [hnot_y, hnot_z, hne_yz.symm, leaveAdjMat_symm]
        · by_cases hbz : b = z
          · rcases hbz.symm with rfl; simp [hnot_z, hne_yz.symm]
          · simp only [ne_eq, hby, hbz, hne_yz.symm, hnot_z, not_false_eq_true, not_true_eq_false,
              false_and, true_and, and_false, ↓reduceIte]
            by_cases hA : leaveAdjMat ω.1 y b = leaveAdjMat ω.1 z b
            · rw [hA]; split_ifs <;> rfl
            · simp only [hmem_iff b hby hbz hA]
      · by_cases hby : b = y
        · rcases hby.symm with rfl
          simp only [ne_eq, hay, haz, hne_yz, hnot_y, not_false_eq_true, not_true_eq_false,
            false_and, true_and, and_false, ↓reduceIte]
          rw [leaveAdjMat_symm ω.1 a y]
          by_cases hA : leaveAdjMat ω.1 y a = leaveAdjMat ω.1 z a
          · rw [hA]; split_ifs <;> rfl
          · simp only [hmem_iff a hay haz hA]
        · by_cases hbz : b = z
          · rcases hbz.symm with rfl
            simp only [ne_eq, hay, haz, hne_yz.symm, hnot_z, not_false_eq_true, not_true_eq_false,
              false_and, true_and, and_false, ↓reduceIte]
            rw [leaveAdjMat_symm ω.1 a z]
            by_cases hA : leaveAdjMat ω.1 y a = leaveAdjMat ω.1 z a
            · rw [hA]; split_ifs <;> rfl
            · simp only [hmem_iff a hay haz hA]
          · simp [hay, haz, hby, hbz]
  refine
    { A := fun ω => leaveAdjMat ω.1
      A_symm := fun ω u v => leaveAdjMat_symm ω.1 u v
      A_diag := fun ω u => leaveAdjMat_diag ω.1 u
      A_zero_one := fun ω u v => leaveAdjMat_zero_or_one ω.1 u v
      p := pVal
      p_nonneg := hp_nonneg
      sum_A_eq := fun ω => by
        have hsum : ∑ u : Fin N, ∑ v : Fin N, leaveAdjMat ω.1 u v =
            ((∑ u : Fin N, (coloredLeaveGraph ω.1).degree u : ℕ) : ℝ) := by
          simp_rw [leaveAdjMat_row_sum, Nat.cast_sum]
        rw [hsum]
        simp_rw [coloredRegular_leave_degree ω]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul, pVal]
        have hN1 : (N : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        field_simp [hN1]
      MoveIdx := MIdx
      rate := moveRate
      rate_nonneg := fun ω y z hyz m => by
        cases m with
        | inl γ => dsimp only [moveRate]; split_ifs <;> norm_num
        | inr p => dsimp only [moveRate]; split_ifs <;> positivity
      target := moveTarget
      flipped := moveFlipped
      flipped_card_le := fun ω y z hyz m hr => by
        cases m with
        | inl γ =>
          dsimp only [moveRate, moveFlipped] at hr ⊢
          by_cases hγ : γ ∈ oppPaths ω.1 y z
          · simp only [hγ, ↓reduceIte]
            rw [pathEndpoints_card_eq_two ω.1 (ne_of_lt hyz) (Finset.mem_filter.mp hγ).1]; omega
          · simp only [hγ, ↓reduceIte] at hr; linarith
        | inr p =>
          rcases p with ⟨γ₁, γ₂⟩
          dsimp only [moveRate, moveFlipped] at hr ⊢
          by_cases h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z
          · simp only [h12, and_self, ↓reduceIte]
            have hc1 := pathEndpoints_card_eq_two ω.1 (ne_of_lt hyz) (Finset.mem_filter.mp h12.1).1
            have hc2 := pathEndpoints_card_eq_two ω.1 (ne_of_lt hyz) (Finset.mem_filter.mp h12.2).1
            exact (Finset.card_union_le _ _).trans (by omega)
          · simp only [h12, ↓reduceIte] at hr; linarith
      flipped_active := fun ω y z hyz m hr w hw => by
        cases m with
        | inl γ =>
          dsimp only [moveRate, moveFlipped] at hr hw
          by_cases hγ : γ ∈ oppPaths ω.1 y z
          · simp only [hγ, ↓reduceIte] at hw
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
          · simp only [hγ, ↓reduceIte] at hr; linarith
        | inr p =>
          rcases p with ⟨γ₁, γ₂⟩
          dsimp only [moveRate, moveFlipped] at hr hw
          by_cases h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z
          · simp only [h12, and_self, ↓reduceIte] at hw
            rcases Finset.mem_union.mp hw with h | h <;>
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          · simp only [h12, ↓reduceIte] at hr; linarith
      target_A := fun ω y z hyz m hr a b => by
        cases m with
        | inl γ =>
          dsimp only [moveRate, moveTarget, moveFlipped] at hr ⊢
          by_cases hγ : γ ∈ oppPaths ω.1 y z
          · rw [dite_eq_left_of_eq_true (eq_true hγ)]
            simp only [ite_eq_left_of_eq_true _ _ (eq_true hγ)]
            have hT : ({γ} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z :=
              Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hγ).1
            have h := hflip_A ω y z hyz {γ} hT a b
            simpa using h
          · simp only [hγ, ↓reduceIte] at hr; linarith
        | inr p =>
          rcases p with ⟨γ₁, γ₂⟩
          dsimp only [moveRate, moveTarget, moveFlipped] at hr ⊢
          by_cases h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z
          · rw [dite_eq_left_of_eq_true (eq_true h12)]
            simp only [ite_eq_left_of_eq_true _ _ (eq_true h12)]
            have hT : ({γ₁, γ₂} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact (Finset.mem_filter.mp h12.1).1
              · exact (Finset.mem_filter.mp h12.2).1
            have h := hflip_A ω y z hyz {γ₁, γ₂} hT a b
            have hbi : ({γ₁, γ₂} : Finset (Finset (AugV N q))).biUnion (pathEndpoints ω.1 y z) =
                pathEndpoints ω.1 y z γ₁ ∪ pathEndpoints ω.1 y z γ₂ := by simp
            simpa [hbi] using h
          · simp only [h12, ↓reduceIte] at hr; linarith
      reversible := fun y z hyz Φ => by
        dsimp only [MIdx]
        simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro γ _
          let inv : ColoredRegularConfig N I H q → ColoredRegularConfig N I H q :=
            fun ω => moveTarget ω y z hyz (Sum.inl γ)
          have hinv : ∀ ω, inv (inv ω) = ω := fun ω => by
            dsimp only [inv, moveTarget]
            by_cases hγ : γ ∈ oppPaths ω.1 y z
            · rw [dite_eq_left_of_eq_true (eq_true hγ)]
              have hT : ({γ} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z :=
                Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hγ).1
              set ω' := flipPathSubset ω.1 (ne_of_lt hyz) {γ} hT
              have hγ' : γ ∈ oppPaths ω' y z := by
                simp only [oppPaths, Finset.mem_filter, ω', flipPathSubset_altPaths]
                refine ⟨(Finset.mem_filter.mp hγ).1, ?_⟩
                rw [flipPathSubset_pathCharge ω.1 (ne_of_lt hyz) {γ} hT (Finset.mem_filter.mp hγ).1]
                simp [(Finset.mem_filter.mp hγ).2]
              rw [dite_eq_left_of_eq_true (eq_true hγ')]
              apply Subtype.ext
              dsimp only [flipPathSubset]
              exact swapComponent_involutive ω.1 (ne_of_lt hyz) (({γ} : Finset _).biUnion id)
                (subset_biUnion_isSwitchClosed ω.1 (ne_of_lt hyz) hT)
            · rw [dite_eq_right_of_eq_false (eq_false hγ), dite_eq_right_of_eq_false (eq_false hγ)]
          have hrate : ∀ ω, moveRate (inv ω) y z hyz (Sum.inl γ) = moveRate ω y z hyz (Sum.inl γ) := fun ω => by
            dsimp only [inv, moveTarget, moveRate]
            by_cases hγ : γ ∈ oppPaths ω.1 y z
            · rw [dite_eq_left_of_eq_true (eq_true hγ), ite_eq_left_of_eq_true _ _ (eq_true hγ)]
              have hT : ({γ} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z :=
                Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hγ).1
              have hγ' : γ ∈ oppPaths (flipPathSubset ω.1 (ne_of_lt hyz) {γ} hT) y z := by
                simp only [oppPaths, Finset.mem_filter, flipPathSubset_altPaths]
                refine ⟨(Finset.mem_filter.mp hγ).1, ?_⟩
                rw [flipPathSubset_pathCharge ω.1 (ne_of_lt hyz) {γ} hT (Finset.mem_filter.mp hγ).1]
                simp [(Finset.mem_filter.mp hγ).2]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hγ')]
            · rw [dite_eq_right_of_eq_false (eq_false hγ), ite_eq_right_of_eq_false _ _ (eq_false hγ)]
          let e : Equiv.Perm (ColoredRegularConfig N I H q) :=
            { toFun := inv, invFun := inv, left_inv := hinv, right_inv := hinv }
          rw [← Equiv.sum_comp e]
          apply Finset.sum_congr rfl; intro ω _
          dsimp only [e, Equiv.coe_fn_mk]
          change moveRate (inv ω) y z hyz (Sum.inl γ) * Φ (inv ω) (inv (inv ω)) =
            moveRate ω y z hyz (Sum.inl γ) * Φ (inv ω) ω
          rw [hrate ω, hinv ω]
        · rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ]
          let invPair : ColoredRegularConfig N I H q × (Finset (AugV N q) × Finset (AugV N q)) →
              ColoredRegularConfig N I H q × (Finset (AugV N q) × Finset (AugV N q)) :=
            fun x =>
              if x.2.1 ∈ posPaths x.1.1 y z ∧ x.2.2 ∈ negPaths x.1.1 y z then
                (moveTarget x.1 y z hyz (Sum.inr x.2), (x.2.2, x.2.1))
              else x
          have hpos_card_eq : ∀ (ω : ColoredRegularConfig N I H q)
              (γ₁ γ₂ : Finset (AugV N q))
              (h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z),
              let hT : ({γ₁, γ₂} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact (Finset.mem_filter.mp h12.1).1
                · exact (Finset.mem_filter.mp h12.2).1
              let ω' := flipPathSubset ω.1 (ne_of_lt hyz) {γ₁, γ₂} hT
              γ₂ ∈ posPaths ω' y z ∧ γ₁ ∈ negPaths ω' y z ∧
              (posPaths ω' y z).card = (posPaths ω.1 y z).card := by
            intro ω γ₁ γ₂ h12 hT ω'
            have hγ2' : γ₂ ∈ posPaths ω' y z := by
              simp only [posPaths, Finset.mem_filter, ω', flipPathSubset_altPaths]
              refine ⟨(Finset.mem_filter.mp h12.2).1, ?_⟩
              rw [flipPathSubset_pathCharge ω.1 (ne_of_lt hyz) {γ₁, γ₂} hT (Finset.mem_filter.mp h12.2).1]
              simp [(Finset.mem_filter.mp h12.2).2]
            have hγ1' : γ₁ ∈ negPaths ω' y z := by
              simp only [negPaths, Finset.mem_filter, ω', flipPathSubset_altPaths]
              refine ⟨(Finset.mem_filter.mp h12.1).1, ?_⟩
              rw [flipPathSubset_pathCharge ω.1 (ne_of_lt hyz) {γ₁, γ₂} hT (Finset.mem_filter.mp h12.1).1]
              simp [(Finset.mem_filter.mp h12.1).2]
            have hset : posPaths ω' y z = insert γ₂ ((posPaths ω.1 y z).erase γ₁) := by
              ext γ
              simp only [posPaths, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, ω',
                flipPathSubset_altPaths]
              constructor
              · rintro ⟨hγ, hc⟩
                rw [flipPathSubset_pathCharge ω.1 (ne_of_lt hyz) {γ₁, γ₂} hT hγ] at hc
                by_cases h1 : γ = γ₁
                · subst h1; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte] at hc
                  linarith [(Finset.mem_filter.mp h12.1).2]
                · by_cases h2 : γ = γ₂
                  · exact Or.inl h2
                  · simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, or_self, ↓reduceIte] at hc
                    exact Or.inr ⟨h1, hγ, hc⟩
              · rintro (rfl | ⟨h1, hγ, hc⟩)
                · exact ⟨(Finset.mem_filter.mp h12.2).1, (Finset.mem_filter.mp hγ2').2⟩
                · refine ⟨hγ, ?_⟩
                  rw [flipPathSubset_pathCharge ω.1 (ne_of_lt hyz) {γ₁, γ₂} hT hγ]
                  have h2 : γ ≠ γ₂ := fun h => by
                    rw [h] at hc; linarith [(Finset.mem_filter.mp h12.2).2]
                  simp [h1, h2, hc]
            have hγ2_not : γ₂ ∉ (posPaths ω.1 y z).erase γ₁ := by
              simp only [Finset.mem_erase, posPaths, Finset.mem_filter]
              rintro ⟨_, _, hc⟩; linarith [(Finset.mem_filter.mp h12.2).2]
            refine ⟨hγ2', hγ1', ?_⟩
            rw [hset, Finset.card_insert_of_notMem hγ2_not, Finset.card_erase_of_mem h12.1]
            have hpos : 0 < (posPaths ω.1 y z).card := Finset.card_pos.mpr ⟨γ₁, h12.1⟩
            omega
          have hmt_val : ∀ (ω : ColoredRegularConfig N I H q) (γ₁ γ₂ : Finset (AugV N q))
              (h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z)
              (hT : ({γ₁, γ₂} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z),
              (moveTarget ω y z hyz (Sum.inr (γ₁, γ₂))).1 = flipPathSubset ω.1 (ne_of_lt hyz) {γ₁, γ₂} hT := by
            intro ω γ₁ γ₂ h12 hT
            dsimp only [moveTarget]
            rw [dite_eq_left_of_eq_true (eq_true h12)]
          have hinvPair : ∀ x, invPair (invPair x) = x := fun ⟨ω, γ₁, γ₂⟩ => by
            dsimp only [invPair]
            by_cases h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h12)]
              have hT : ({γ₁, γ₂} : Finset (Finset (AugV N q))) ⊆ altPaths ω.1 y z := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact (Finset.mem_filter.mp h12.1).1
                · exact (Finset.mem_filter.mp h12.2).1
              have hω'_eq := hmt_val ω γ₁ γ₂ h12 hT
              have ⟨hγ2', hγ1', _⟩ := hpos_card_eq ω γ₁ γ₂ h12
              have h21' : γ₂ ∈ posPaths (moveTarget ω y z hyz (Sum.inr (γ₁, γ₂))).1 y z ∧
                  γ₁ ∈ negPaths (moveTarget ω y z hyz (Sum.inr (γ₁, γ₂))).1 y z := by
                rw [hω'_eq]; exact ⟨hγ2', hγ1'⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true h21')]
              apply Prod.ext
              · apply Subtype.ext
                have hT' : ({γ₂, γ₁} : Finset (Finset (AugV N q))) ⊆
                    altPaths (moveTarget ω y z hyz (Sum.inr (γ₁, γ₂))).1 y z := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact (Finset.mem_filter.mp h21'.1).1
                  · exact (Finset.mem_filter.mp h21'.2).1
                rw [hmt_val _ γ₂ γ₁ h21' hT']
                have hpair_comm : ({γ₂, γ₁} : Finset (Finset (AugV N q))) = {γ₁, γ₂} := by
                  ext u; simp; tauto
                have hbi_eq : ({γ₂, γ₁} : Finset (Finset (AugV N q))).biUnion id =
                    ({γ₁, γ₂} : Finset (Finset (AugV N q))).biUnion id := by rw [hpair_comm]
                dsimp only [flipPathSubset]
                simp_rw [hω'_eq, flipPathSubset, hbi_eq]
                exact swapComponent_involutive ω.1 (ne_of_lt hyz)
                  (({γ₁, γ₂} : Finset _).biUnion id) (subset_biUnion_isSwitchClosed ω.1 (ne_of_lt hyz) hT)
              · rfl
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h12), ite_eq_right_of_eq_false _ _ (eq_false h12)]
          let ePair : Equiv.Perm (ColoredRegularConfig N I H q ×
              (Finset (AugV N q) × Finset (AugV N q))) :=
            { toFun := invPair, invFun := invPair, left_inv := hinvPair, right_inv := hinvPair }
          rw [← Equiv.sum_comp ePair]
          apply Finset.sum_congr rfl
          rintro ⟨ω, γ₁, γ₂⟩ _
          dsimp only [ePair, Equiv.coe_fn_mk, invPair]
          by_cases h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h12)]
            have ⟨hγ2', hγ1', hcard'⟩ := hpos_card_eq ω γ₁ γ₂ h12
            have htarg_back : moveTarget (moveTarget ω y z hyz (Sum.inr (γ₁, γ₂))) y z hyz
                (Sum.inr (γ₂, γ₁)) = ω := by
              have h := congrArg Prod.fst (hinvPair (ω, γ₁, γ₂))
              dsimp only [invPair] at h
              rw [ite_eq_left_of_eq_true _ _ (eq_true h12)] at h
              have h12' : γ₂ ∈ posPaths (moveTarget ω y z hyz (Sum.inr (γ₁, γ₂))).1 y z ∧
                  γ₁ ∈ negPaths (moveTarget ω y z hyz (Sum.inr (γ₁, γ₂))).1 y z := by
                dsimp only [moveTarget]; rw [dite_eq_left_of_eq_true (eq_true h12)]; exact ⟨hγ2', hγ1'⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true h12')] at h
              exact h
            have hrate_eq : moveRate (moveTarget ω y z hyz (Sum.inr (γ₁, γ₂))) y z hyz
                (Sum.inr (γ₂, γ₁)) = moveRate ω y z hyz (Sum.inr (γ₁, γ₂)) := by
              dsimp only [moveRate, moveTarget]
              rw [dite_eq_left_of_eq_true (eq_true h12), ite_eq_left_of_eq_true _ _ (eq_true ⟨hγ2', hγ1'⟩),
                ite_eq_left_of_eq_true _ _ (eq_true h12), hcard']
            rw [htarg_back, hrate_eq]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h12)]
            dsimp only [moveRate]; rw [ite_eq_right_of_eq_false _ _ (eq_false h12), zero_mul, zero_mul]
      rate_one_endpoint := fun ω y z hyz w hwy hwz hneA => by
        have hw : w ∈ activeEndpoints ω.1 y z :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hwz, hneA⟩
        obtain ⟨γ₀, ⟨hγ₀, hwγ₀⟩, huniq⟩ := activeEndpoint_unique_path ω.1 (ne_of_lt hyz) hw
        dsimp only [MIdx]
        rw [Fintype.sum_sum_type]
        rcases pathCharge_trichotomy ω.1 (ne_of_lt hyz) hγ₀ with h0 | h2 | hm2
        · have hγ₀_opp : γ₀ ∈ oppPaths ω.1 y z := Finset.mem_filter.mpr ⟨hγ₀, h0⟩
          have hleft : ∑ γ : Finset (AugV N q),
              (if w ∈ moveFlipped ω y z hyz (Sum.inl γ) then moveRate ω y z hyz (Sum.inl γ) else 0) = 1 := by
            rw [Finset.sum_eq_single γ₀]
            · dsimp only [moveFlipped, moveRate]; simp only [hγ₀_opp, hwγ₀, ↓reduceIte]
            · intro γ _ hne
              dsimp only [moveFlipped, moveRate]
              by_cases hγ : γ ∈ oppPaths ω.1 y z
              · simp only [hγ, ↓reduceIte]
                by_cases hwm : w ∈ pathEndpoints ω.1 y z γ
                · exact (hne (huniq γ ⟨(Finset.mem_filter.mp hγ).1, hwm⟩)).elim
                · simp only [hwm, ↓reduceIte]
              · simp only [hγ, ↓reduceIte, Finset.notMem_empty]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hright : ∑ p : Finset (AugV N q) × Finset (AugV N q),
              (if w ∈ moveFlipped ω y z hyz (Sum.inr p) then moveRate ω y z hyz (Sum.inr p) else 0) = 0 := by
            apply Finset.sum_eq_zero; rintro ⟨γ₁, γ₂⟩ _
            dsimp only [moveFlipped, moveRate]
            by_cases h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z
            · simp only [ite_eq_left_of_eq_true _ _ (eq_true h12)]
              have hnot : w ∉ pathEndpoints ω.1 y z γ₁ ∪ pathEndpoints ω.1 y z γ₂ := by
                intro hm
                rcases Finset.mem_union.mp hm with hm1 | hm2
                · have heq := huniq γ₁ ⟨(Finset.mem_filter.mp h12.1).1, hm1⟩
                  rw [heq] at h12; linarith [(Finset.mem_filter.mp h12.1).2]
                · have heq := huniq γ₂ ⟨(Finset.mem_filter.mp h12.2).1, hm2⟩
                  rw [heq] at h12; linarith [(Finset.mem_filter.mp h12.2).2]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
            · simp only [ite_eq_right_of_eq_false _ _ (eq_false h12), Finset.notMem_empty, ↓reduceIte]
          rw [hleft, hright, add_zero]
        · have hγ₀_pos : γ₀ ∈ posPaths ω.1 y z := Finset.mem_filter.mpr ⟨hγ₀, h2⟩
          have hleft : ∑ γ : Finset (AugV N q),
              (if w ∈ moveFlipped ω y z hyz (Sum.inl γ) then moveRate ω y z hyz (Sum.inl γ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro γ _
            dsimp only [moveFlipped, moveRate]
            by_cases hγ : γ ∈ oppPaths ω.1 y z
            · simp only [hγ, ↓reduceIte]
              have hnot : w ∉ pathEndpoints ω.1 y z γ := by
                intro hm
                have heq := huniq γ ⟨(Finset.mem_filter.mp hγ).1, hm⟩
                rw [heq] at hγ; linarith [(Finset.mem_filter.mp hγ).2]
              simp only [hnot, ↓reduceIte]
            · simp only [hγ, ↓reduceIte, Finset.notMem_empty]
          have hright : ∑ p : Finset (AugV N q) × Finset (AugV N q),
              (if w ∈ moveFlipped ω y z hyz (Sum.inr p) then moveRate ω y z hyz (Sum.inr p) else 0) = 1 := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single γ₀]
            · have hterm : ∀ γ₂ : Finset (AugV N q),
                  (if w ∈ moveFlipped ω y z hyz (Sum.inr (γ₀, γ₂)) then
                    moveRate ω y z hyz (Sum.inr (γ₀, γ₂)) else 0) =
                  if γ₂ ∈ negPaths ω.1 y z then 1 / ((posPaths ω.1 y z).card : ℝ) else 0 := by
                intro γ₂
                dsimp only [moveFlipped, moveRate]
                by_cases h2n : γ₂ ∈ negPaths ω.1 y z
                · have h12 : γ₀ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z := ⟨hγ₀_pos, h2n⟩
                  simp only [ite_eq_left_of_eq_true _ _ (eq_true h12),
                    ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_union_left _ hwγ₀)),
                    ite_eq_left_of_eq_true _ _ (eq_true h2n)]
                · have hnot : ¬(γ₀ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z) := fun h => h2n h.2
                  simp only [ite_eq_right_of_eq_false _ _ (eq_false hnot),
                    ite_eq_right_of_eq_false _ _ (eq_false h2n), Finset.notMem_empty, ↓reduceIte]
              simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
              rw [← coloredRegular_posPaths_eq_negPaths ω (ne_of_lt hyz)]
              have hkpos : (0 : ℝ) < ((posPaths ω.1 y z).card : ℝ) :=
                Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨γ₀, hγ₀_pos⟩)
              field_simp [ne_of_gt hkpos]
            · intro γ₁ _ hne
              apply Finset.sum_eq_zero; intro γ₂ _
              dsimp only [moveFlipped, moveRate]
              by_cases h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z
              · simp only [ite_eq_left_of_eq_true _ _ (eq_true h12)]
                have hnot : w ∉ pathEndpoints ω.1 y z γ₁ ∪ pathEndpoints ω.1 y z γ₂ := by
                  intro hm
                  rcases Finset.mem_union.mp hm with hm1 | hm2
                  · exact hne (huniq γ₁ ⟨(Finset.mem_filter.mp h12.1).1, hm1⟩)
                  · have heq := huniq γ₂ ⟨(Finset.mem_filter.mp h12.2).1, hm2⟩
                    rw [heq] at h12; linarith [(Finset.mem_filter.mp h12.2).2]
                rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
              · simp only [ite_eq_right_of_eq_false _ _ (eq_false h12), Finset.notMem_empty, ↓reduceIte]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hleft, hright, zero_add]
        · have hγ₀_neg : γ₀ ∈ negPaths ω.1 y z := Finset.mem_filter.mpr ⟨hγ₀, hm2⟩
          have hleft : ∑ γ : Finset (AugV N q),
              (if w ∈ moveFlipped ω y z hyz (Sum.inl γ) then moveRate ω y z hyz (Sum.inl γ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro γ _
            dsimp only [moveFlipped, moveRate]
            by_cases hγ : γ ∈ oppPaths ω.1 y z
            · simp only [hγ, ↓reduceIte]
              have hnot : w ∉ pathEndpoints ω.1 y z γ := by
                intro hm
                have heq := huniq γ ⟨(Finset.mem_filter.mp hγ).1, hm⟩
                rw [heq] at hγ; linarith [(Finset.mem_filter.mp hγ).2]
              simp only [hnot, ↓reduceIte]
            · simp only [hγ, ↓reduceIte, Finset.notMem_empty]
          have hright : ∑ p : Finset (AugV N q) × Finset (AugV N q),
              (if w ∈ moveFlipped ω y z hyz (Sum.inr p) then moveRate ω y z hyz (Sum.inr p) else 0) = 1 := by
            rw [Fintype.sum_prod_type_right, Finset.sum_eq_single γ₀]
            · have hterm : ∀ γ₁ : Finset (AugV N q),
                  (if w ∈ moveFlipped ω y z hyz (Sum.inr (γ₁, γ₀)) then
                    moveRate ω y z hyz (Sum.inr (γ₁, γ₀)) else 0) =
                  if γ₁ ∈ posPaths ω.1 y z then 1 / ((posPaths ω.1 y z).card : ℝ) else 0 := by
                intro γ₁
                dsimp only [moveFlipped, moveRate]
                by_cases h1p : γ₁ ∈ posPaths ω.1 y z
                · have h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₀ ∈ negPaths ω.1 y z := ⟨h1p, hγ₀_neg⟩
                  simp only [ite_eq_left_of_eq_true _ _ (eq_true h12),
                    ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_union_right _ hwγ₀)),
                    ite_eq_left_of_eq_true _ _ (eq_true h1p)]
                · have hnot : ¬(γ₁ ∈ posPaths ω.1 y z ∧ γ₀ ∈ negPaths ω.1 y z) := fun h => h1p h.1
                  simp only [ite_eq_right_of_eq_false _ _ (eq_false hnot),
                    ite_eq_right_of_eq_false _ _ (eq_false h1p), Finset.notMem_empty, ↓reduceIte]
              simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
              have hkpos : (0 : ℝ) < ((posPaths ω.1 y z).card : ℝ) := by
                rw [coloredRegular_posPaths_eq_negPaths ω (ne_of_lt hyz)]
                exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨γ₀, hγ₀_neg⟩)
              field_simp [ne_of_gt hkpos]
            · intro γ₂ _ hne
              apply Finset.sum_eq_zero; intro γ₁ _
              dsimp only [moveFlipped, moveRate]
              by_cases h12 : γ₁ ∈ posPaths ω.1 y z ∧ γ₂ ∈ negPaths ω.1 y z
              · simp only [ite_eq_left_of_eq_true _ _ (eq_true h12)]
                have hnot : w ∉ pathEndpoints ω.1 y z γ₁ ∪ pathEndpoints ω.1 y z γ₂ := by
                  intro hm
                  rcases Finset.mem_union.mp hm with hm1 | hm2
                  · have heq := huniq γ₁ ⟨(Finset.mem_filter.mp h12.1).1, hm1⟩
                    rw [heq] at h12; linarith [(Finset.mem_filter.mp h12.1).2]
                  · exact hne (huniq γ₂ ⟨(Finset.mem_filter.mp h12.2).1, hm2⟩)
                rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
              · simp only [ite_eq_right_of_eq_false _ _ (eq_false h12), Finset.notMem_empty, ↓reduceIte]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hleft, hright, zero_add] }

/-! ### Part 4: Lemma A.3 (`lem:app-laplacian`) — Line-Graph Laplacian Identity & Square Bound -/

/-- A function `c : Fin N → Fin N → ℝ` representing weights on unordered pairs `binom([N], 2)`
    is symmetric with zero diagonal. -/
def IsSymZeroDiag {N : ℕ} (c : Fin N → Fin N → ℝ) : Prop :=
  (∀ u v, c u v = c v u) ∧ (∀ u, c u u = 0)

/-- Inner product on unordered pairs `binom([N], 2)`: `(1/2) ∑_{u, v} g_{uv} h_{uv}`. -/
noncomputable def pairInner {N : ℕ} (g h : Fin N → Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, g u v * h u v

/-- Squared `ℓ²` norm on unordered pairs `binom([N], 2)`: `∑_{u < v} c_{uv}^2 = (1/2) ∑_{u,v} c_{uv}^2`. -/
noncomputable def pairNormSq {N : ℕ} (c : Fin N → Fin N → ℝ) : ℝ :=
  pairInner c c

lemma pairNormSq_nonneg {N : ℕ} (c : Fin N → Fin N → ℝ) : 0 ≤ pairNormSq c := by
  unfold pairNormSq pairInner
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Mean value `c̄ = M_pairs⁻¹ ∑_{u < v} c_{uv} = (N(N-1))⁻¹ ∑_{u, v} c_{uv}`. -/
noncomputable def pairMean {N : ℕ} (c : Fin N → Fin N → ℝ) : ℝ :=
  (∑ u : Fin N, ∑ v : Fin N, c u v) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Centered weight `c_0(u, v) = c(u, v) - c̄` for `u ≠ v` (`0` on diagonal). -/
noncomputable def pairCenter {N : ℕ} (c : Fin N → Fin N → ℝ) (u v : Fin N) : ℝ :=
  if u = v then 0 else c u v - pairMean c

lemma pairCenter_symZeroDiag {N : ℕ} {c : Fin N → Fin N → ℝ} (hc : IsSymZeroDiag c) :
    IsSymZeroDiag (pairCenter c) := by
  refine ⟨fun u v => ?_, fun u => by simp [pairCenter]⟩
  unfold pairCenter
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', hc.1 u v]

lemma pairCenter_sum_zero {N : ℕ} (hN : 2 ≤ N) {c : Fin N → Fin N → ℝ} (hc : IsSymZeroDiag c) :
    ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v = 0 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hterm : ∀ u v : Fin N, pairCenter c u v = c u v - (if u = v then 0 else pairMean c) := by
    intro u v; unfold pairCenter; split_ifs with h
    · subst h; rw [hc.2]; ring
    · rfl
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hconst : ∑ u : Fin N, ∑ v : Fin N, (if u = v then (0 : ℝ) else pairMean c) =
      (N : ℝ) * ((N : ℝ) - 1) * pairMean c := by
    have hrow : ∀ u : Fin N, ∑ v : Fin N, (if u = v then (0 : ℝ) else pairMean c) =
        ((N : ℝ) - 1) * pairMean c := by
      intro u
      have h1 : ∑ v : Fin N, (if u = v then (0 : ℝ) else pairMean c) =
          ∑ v ∈ Finset.univ.erase u, pairMean c := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
        simp only [↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro v hv
        have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        simp only [hne, ↓reduceIte]
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1N : 1 ≤ N := by omega
      rw [Nat.cast_sub h1N, Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hconst]
  unfold pairMean
  field_simp [hN0, hN1]
  ring

lemma pairNormSq_center_le {N : ℕ} (hN : 2 ≤ N) {c : Fin N → Fin N → ℝ} (hc : IsSymZeroDiag c) :
    pairNormSq (pairCenter c) ≤ pairNormSq c := by
  have hzero := pairCenter_sum_zero hN hc
  have hinner : ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v * (if u = v then (0 : ℝ) else pairMean c) = 0 := by
    have ht : ∀ u v : Fin N, pairCenter c u v * (if u = v then (0 : ℝ) else pairMean c) =
        pairMean c * pairCenter c u v := by
      intro u v; unfold pairCenter; split_ifs <;> ring
    simp_rw [ht, ← Finset.mul_sum, hzero, mul_zero]
  have hexp : ∑ u : Fin N, ∑ v : Fin N, c u v * c u v =
      ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v * pairCenter c u v +
      ∑ u : Fin N, ∑ v : Fin N, (if u = v then (0 : ℝ) else pairMean c) ^ 2 := by
    have hsplit : ∀ u v : Fin N, c u v = pairCenter c u v + (if u = v then (0 : ℝ) else pairMean c) := by
      intro u v; unfold pairCenter; split_ifs with h
      · subst h; rw [hc.2]; ring
      · ring
    have hsq : ∀ u v : Fin N, c u v * c u v =
        pairCenter c u v * pairCenter c u v +
        2 * (pairCenter c u v * (if u = v then (0 : ℝ) else pairMean c)) +
        (if u = v then (0 : ℝ) else pairMean c) ^ 2 := by
      intro u v; rw [hsplit u v]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hinner]; ring
  unfold pairNormSq pairInner
  have hnn : 0 ≤ ∑ u : Fin N, ∑ v : Fin N, (if u = v then (0 : ℝ) else pairMean c) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Unnormalized line-graph Laplacian `(D g)_{uv} = (2 N - 2) g_{uv} - (∑_w g_{uw}) - (∑_w g_{vw})`
    for `u ≠ v` (`0` for `u = v`). -/
noncomputable def lineLaplacian {N : ℕ} (g : Fin N → Fin N → ℝ) (u v : Fin N) : ℝ :=
  if u = v then 0 else (2 * (N : ℝ) - 2) * g u v - (∑ w : Fin N, g u w) - (∑ w : Fin N, g v w)

lemma lineLaplacian_symZeroDiag {N : ℕ} {g : Fin N → Fin N → ℝ} (hg : IsSymZeroDiag g) :
    IsSymZeroDiag (lineLaplacian g) := by
  refine ⟨fun u v => ?_, fun u => by simp [lineLaplacian]⟩
  unfold lineLaplacian
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceIte, hg.1 u v]; ring

/-- Closed-form inverse `g = D⁻¹(c - c̄ 1)` on `1^⊥` for `N ≥ 3`:
    `g_{uv} = (c_0)_{uv} / (2N - 2) + (r_u + r_v) / (N (2N - 2))` (`u ≠ v`),
    where `r_u = ∑_w (c_0)_{uw}` is the row sum of the centered weight `c_0 = pairCenter c`. -/
noncomputable def lineLaplacianInv {N : ℕ} (c : Fin N → Fin N → ℝ) (u v : Fin N) : ℝ :=
  if u = v then 0
  else pairCenter c u v / (2 * (N : ℝ) - 2) +
    ((∑ w : Fin N, pairCenter c u w) + (∑ w : Fin N, pairCenter c v w)) /
      ((N : ℝ) * (2 * (N : ℝ) - 2))

lemma lineLaplacianInv_symZeroDiag {N : ℕ} {c : Fin N → Fin N → ℝ} (hc : IsSymZeroDiag c) :
    IsSymZeroDiag (lineLaplacianInv c) := by
  have hc0 := pairCenter_symZeroDiag hc
  refine ⟨fun u v => ?_, fun u => by simp [lineLaplacianInv]⟩
  unfold lineLaplacianInv
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceIte, hc0.1 u v]; ring

/-- Exact inverse identity: `lineLaplacian (lineLaplacianInv c) = pairCenter c` for all `N ≥ 3`. -/
theorem lineLaplacian_inv_spec {N : ℕ} (hN : 3 ≤ N) {c : Fin N → Fin N → ℝ}
    (hc : IsSymZeroDiag c) (u v : Fin N) :
    lineLaplacian (lineLaplacianInv c) u v = pairCenter c u v := by
  have hc0 := pairCenter_symZeroDiag hc
  have hsum0 := pairCenter_sum_zero (by omega : 2 ≤ N) hc
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have h2N2 : 2 * (N : ℝ) - 2 ≠ 0 := by linarith
  set r : Fin N → ℝ := fun x => ∑ w : Fin N, pairCenter c x w
  have hr_sum : ∑ x : Fin N, r x = 0 := hsum0
  have hrow_g : ∀ x : Fin N, ∑ w : Fin N, lineLaplacianInv c x w = r x / (N : ℝ) := by
    intro x
    have hsplit : ∀ w : Fin N, lineLaplacianInv c x w =
        pairCenter c x w / (2 * (N : ℝ) - 2) +
        (if x = w then (0 : ℝ) else (r x + r w) / ((N : ℝ) * (2 * (N : ℝ) - 2))) := by
      intro w; unfold lineLaplacianInv
      split_ifs with h
      · subst h; rw [hc0.2]; ring
      · rfl
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_div]
    have h2 : ∑ w : Fin N, (if x = w then (0 : ℝ) else (r x + r w) / ((N : ℝ) * (2 * (N : ℝ) - 2))) =
        ((N : ℝ) - 2) * r x / ((N : ℝ) * (2 * (N : ℝ) - 2)) := by
      have hsub : ∑ w : Fin N, (if x = w then (0 : ℝ) else r x + r w) =
          (∑ w : Fin N, (r x + r w)) - (r x + r x) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
        simp only [↓reduceIte, add_zero]
        have heq : ∑ w ∈ Finset.univ.erase x, (if x = w then (0 : ℝ) else r x + r w) =
            ∑ w ∈ Finset.univ.erase x, (r x + r w) :=
          Finset.sum_congr rfl fun w hw => by
            have hne : x ≠ w := (Finset.ne_of_mem_erase hw).symm
            simp only [hne, ↓reduceIte]
        rw [heq]
        have hfull := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun w => r x + r w) (Finset.mem_univ x)
        linarith
      have hdiv : ∀ w : Fin N,
          (if x = w then (0 : ℝ) else (r x + r w) / ((N : ℝ) * (2 * (N : ℝ) - 2))) =
          (if x = w then (0 : ℝ) else r x + r w) / ((N : ℝ) * (2 * (N : ℝ) - 2)) := by
        intro w; split_ifs <;> simp
      simp_rw [hdiv, ← Finset.sum_div, hsub, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr_sum]
      ring
    rw [h2]
    change r x / (2 * (N : ℝ) - 2) + ((N : ℝ) - 2) * r x / ((N : ℝ) * (2 * (N : ℝ) - 2)) = r x / (N : ℝ)
    have h2eq : 2 * (N : ℝ) - 2 = 2 * ((N : ℝ) - 1) := by ring
    rw [h2eq]
    field_simp [hN0, hN1]
    ring
  unfold lineLaplacian
  by_cases huv : u = v
  · subst huv; simp [pairCenter]
  · simp only [huv, ↓reduceIte, hrow_g u, hrow_g v]
    unfold lineLaplacianInv
    simp only [huv, ↓reduceIte]
    change (2 * (N : ℝ) - 2) * (pairCenter c u v / (2 * (N : ℝ) - 2) +
        (r u + r v) / ((N : ℝ) * (2 * (N : ℝ) - 2))) - r u / (N : ℝ) - r v / (N : ℝ) =
      pairCenter c u v
    have h2eq : 2 * (N : ℝ) - 2 = 2 * ((N : ℝ) - 1) := by ring
    rw [h2eq]
    field_simp [hN0, hN1]
    ring

/-- **Lemma A.3(i):** Spectral bounds on the line-graph Laplacian `D` of `L(K_N)` for `N ≥ 3`:
    `g^T D g ≤ ‖c‖^2 / N` (where `g = lineLaplacianInv c`) and `c^T D c ≤ 2 N ‖c‖^2`. -/
theorem lemma_A3_line_laplacian_spectral {N : ℕ} (hN : 3 ≤ N) {c : Fin N → Fin N → ℝ}
    (hc : IsSymZeroDiag c) :
    pairInner (lineLaplacianInv c) (lineLaplacian (lineLaplacianInv c)) ≤ pairNormSq c / (N : ℝ) ∧
    pairInner c (lineLaplacian c) ≤ 2 * (N : ℝ) * pairNormSq c := by
  have hc0 := pairCenter_symZeroDiag hc
  have hsum0 := pairCenter_sum_zero (by omega : 2 ≤ N) hc
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N2_pos : (0 : ℝ) < 2 * (N : ℝ) - 2 := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set r : Fin N → ℝ := fun x => ∑ w : Fin N, pairCenter c x w
  -- First prove `∑ r_u^2 ≤ (N - 2) ∑_{u, v} (c_0)_{uv}^2` via Cauchy–Schwarz + orthogonality of `c_1`!
  -- Actually even simpler: for ANY symmetric zero-diagonal `h`, let `R_u = ∑_v h_{uv}` and `S = ∑_u R_u`.
  -- Consider `q(u, v) = (if u = v then 0 else R_u + R_v) / (N - 2)`.
  -- Compute `∑_{u, v} (h_{uv} - q_{uv})^2 ≥ 0`:
  -- `∑_{u, v} h_{uv} q_{uv} = 2 / (N - 2) ∑_u R_u^2`, and
  -- `∑_{u, v} q_{uv}^2 = (2 (N - 2) ∑_u R_u^2 + 2 S^2) / (N - 2)^2`!
  -- Wait: when `S = 0` (`h = c_0`), `∑_{u, v} q_{uv}^2 = (2 / (N - 2)) ∑_u R_u^2`!
  -- Therefore `∑_{u, v} (c_0)_{uv}^2 - (2 / (N - 2)) ∑_u r_u^2 = ∑_{u, v} ((c_0)_{uv} - q_{uv})^2 ≥ 0`!!
  have hr_sq_le : 2 * ∑ u : Fin N, r u ^ 2 ≤ ((N : ℝ) - 2) * ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v ^ 2 := by
    let q : Fin N → Fin N → ℝ := fun u v => if u = v then 0 else (r u + r v) / ((N : ℝ) - 2)
    have hnn : 0 ≤ ∑ u : Fin N, ∑ v : Fin N, (pairCenter c u v - q u v) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcross : ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v * q u v =
        2 * (∑ u : Fin N, r u ^ 2) / ((N : ℝ) - 2) := by
      have ht : ∀ u v : Fin N, pairCenter c u v * q u v =
          pairCenter c u v * (r u + r v) / ((N : ℝ) - 2) := by
        intro u v; dsimp only [q]; split_ifs with h
        · subst h; rw [hc0.2]; ring
        · ring
      simp_rw [ht, ← Finset.sum_div]
      have hnum : ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v * (r u + r v) =
          2 * ∑ u : Fin N, r u ^ 2 := by
        have h1 : ∀ u v : Fin N, pairCenter c u v * (r u + r v) =
            pairCenter c u v * r u + pairCenter c v u * r v := by
          intro u v; rw [hc0.1 u v]; ring
        simp_rw [h1, Finset.sum_add_distrib]
        have ha : ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v * r u = ∑ u : Fin N, r u ^ 2 := by
          apply Finset.sum_congr rfl; intro u _
          rw [← Finset.sum_mul]; change r u * r u = r u ^ 2; ring
        have hb : ∑ u : Fin N, ∑ v : Fin N, pairCenter c v u * r v = ∑ v : Fin N, r v ^ 2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [← Finset.sum_mul]; change r v * r v = r v ^ 2; ring
        rw [ha, hb]; ring
      rw [hnum]
    have hqsq : ∑ u : Fin N, ∑ v : Fin N, q u v ^ 2 =
        2 * (∑ u : Fin N, r u ^ 2) / ((N : ℝ) - 2) := by
      have ht : ∀ u v : Fin N, q u v ^ 2 =
          (if u = v then (0 : ℝ) else (r u + r v) ^ 2) / ((N : ℝ) - 2) ^ 2 := by
        intro u v; dsimp only [q]; split_ifs
        · simp
        · rw [div_pow]
      simp_rw [ht, ← Finset.sum_div]
      have hnum : ∑ u : Fin N, ∑ v : Fin N, (if u = v then (0 : ℝ) else (r u + r v) ^ 2) =
          2 * ((N : ℝ) - 2) * ∑ u : Fin N, r u ^ 2 := by
        have hsub : ∀ u : Fin N, ∑ v : Fin N, (if u = v then (0 : ℝ) else (r u + r v) ^ 2) =
            (∑ v : Fin N, (r u + r v) ^ 2) - (2 * r u) ^ 2 := by
          intro u
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
          simp only [↓reduceIte, add_zero]
          have heq : ∑ v ∈ Finset.univ.erase u, (if u = v then (0 : ℝ) else (r u + r v) ^ 2) =
              ∑ v ∈ Finset.univ.erase u, (r u + r v) ^ 2 :=
            Finset.sum_congr rfl fun v hv => by
              have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
              simp only [hne, ↓reduceIte]
          rw [heq]
          have hfull := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun v => (r u + r v) ^ 2)
            (Finset.mem_univ u)
          linarith [show (r u + r u) ^ 2 = (2 * r u) ^ 2 by ring]
        simp_rw [hsub, Finset.sum_sub_distrib]
        have hexp : ∀ u v : Fin N, (r u + r v) ^ 2 = r u ^ 2 + 2 * (r u * r v) + r v ^ 2 := by
          intro u v; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcross0 : ∑ u : Fin N, r u * ∑ v : Fin N, r v = 0 := by
          have : ∑ v : Fin N, r v = 0 := hsum0
          simp [this]
        have h4 : ∑ u : Fin N, (2 * r u) ^ 2 = 4 * ∑ u : Fin N, r u ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
        rw [hcross0, h4, ← Finset.mul_sum]; ring
      rw [hnum]
      field_simp [ne_of_gt hN2_pos]
    have hexp2 : ∑ u : Fin N, ∑ v : Fin N, (pairCenter c u v - q u v) ^ 2 =
        (∑ u : Fin N, ∑ v : Fin N, pairCenter c u v ^ 2) -
        2 * (∑ u : Fin N, ∑ v : Fin N, pairCenter c u v * q u v) +
        (∑ u : Fin N, ∑ v : Fin N, q u v ^ 2) := by
      have h1 : ∀ u v : Fin N, (pairCenter c u v - q u v) ^ 2 =
          pairCenter c u v ^ 2 - 2 * (pairCenter c u v * q u v) + q u v ^ 2 := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp2, hcross, hqsq] at hnn
    have hle : 2 * (∑ u : Fin N, r u ^ 2) / ((N : ℝ) - 2) ≤
        ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v ^ 2 := by linarith
    exact (div_le_iff₀ hN2_pos).mp hle |>.trans_eq (by ring)
  constructor
  · -- Part 1: `pairInner g (D g) ≤ pairNormSq c / N`
    have hDg : ∀ u v, lineLaplacian (lineLaplacianInv c) u v = pairCenter c u v :=
      lineLaplacian_inv_spec hN hc
    have hcalc : pairInner (lineLaplacianInv c) (lineLaplacian (lineLaplacianInv c)) =
        pairNormSq (pairCenter c) / (2 * (N : ℝ) - 2) +
        (∑ u : Fin N, r u ^ 2) / ((N : ℝ) * (2 * (N : ℝ) - 2)) := by
      unfold pairInner pairNormSq
      simp_rw [hDg]
      have ht : ∀ u v : Fin N, lineLaplacianInv c u v * pairCenter c u v =
          pairCenter c u v * pairCenter c u v / (2 * (N : ℝ) - 2) +
          (r u + r v) * pairCenter c u v / ((N : ℝ) * (2 * (N : ℝ) - 2)) := by
        intro u v; unfold lineLaplacianInv; split_ifs with h
        · subst h; rw [hc0.2]; ring
        · ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_div]
      have hnum : ∑ u : Fin N, ∑ v : Fin N, (r u + r v) * pairCenter c u v =
          2 * ∑ u : Fin N, r u ^ 2 := by
        have h1 : ∀ u v : Fin N, (r u + r v) * pairCenter c u v =
            pairCenter c u v * r u + pairCenter c v u * r v := by
          intro u v; rw [hc0.1 u v]; ring
        simp_rw [h1, Finset.sum_add_distrib]
        have ha : ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v * r u = ∑ u : Fin N, r u ^ 2 := by
          apply Finset.sum_congr rfl; intro u _; rw [← Finset.sum_mul]; change r u * r u = _; ring
        have hb : ∑ u : Fin N, ∑ v : Fin N, pairCenter c v u * r v = ∑ v : Fin N, r v ^ 2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _; rw [← Finset.sum_mul]; change r v * r v = _; ring
        rw [ha, hb]; ring
      rw [hnum]; unfold pairInner; ring
    rw [hcalc]
    have hsum_sq : ∑ u : Fin N, ∑ v : Fin N, pairCenter c u v ^ 2 = 2 * pairNormSq (pairCenter c) := by
      unfold pairNormSq pairInner; simp_rw [sq]; ring
    have hr_bound : ∑ u : Fin N, r u ^ 2 ≤ ((N : ℝ) - 2) * pairNormSq (pairCenter c) := by
      rw [hsum_sq] at hr_sq_le; linarith
    have hstep : pairNormSq (pairCenter c) / (2 * (N : ℝ) - 2) +
        (∑ u : Fin N, r u ^ 2) / ((N : ℝ) * (2 * (N : ℝ) - 2)) ≤
        pairNormSq (pairCenter c) / (N : ℝ) := by
      have h1 : (∑ u : Fin N, r u ^ 2) / ((N : ℝ) * (2 * (N : ℝ) - 2)) ≤
          ((N : ℝ) - 2) * pairNormSq (pairCenter c) / ((N : ℝ) * (2 * (N : ℝ) - 2)) :=
        div_le_div_of_nonneg_right hr_bound (by positivity)
      have h2 : pairNormSq (pairCenter c) / (2 * (N : ℝ) - 2) +
          ((N : ℝ) - 2) * pairNormSq (pairCenter c) / ((N : ℝ) * (2 * (N : ℝ) - 2)) =
          pairNormSq (pairCenter c) / (N : ℝ) := by
        have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
        have h2eq : 2 * (N : ℝ) - 2 = 2 * ((N : ℝ) - 1) := by ring
        rw [h2eq]; field_simp [ne_of_gt hN_pos, hN1]; ring
      linarith
    exact hstep.trans (div_le_div_of_nonneg_right (pairNormSq_center_le (by omega) hc) (le_of_lt hN_pos))
  · -- Part 2: `pairInner c (D c) ≤ 2 * N * pairNormSq c`
    have hcalc : pairInner c (lineLaplacian c) =
        (2 * (N : ℝ) - 2) * pairNormSq c - ∑ u : Fin N, (∑ w : Fin N, c u w) ^ 2 := by
      unfold pairInner pairNormSq
      have ht : ∀ u v : Fin N, c u v * lineLaplacian c u v =
          (2 * (N : ℝ) - 2) * (c u v * c u v) -
          c u v * (∑ w : Fin N, c u w) - c v u * (∑ w : Fin N, c v w) := by
        intro u v; unfold lineLaplacian; split_ifs with h
        · subst h; rw [hc.2]; ring
        · rw [hc.1 u v]; ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have ha : ∑ u : Fin N, ∑ v : Fin N, c u v * (∑ w : Fin N, c u w) =
          ∑ u : Fin N, (∑ w : Fin N, c u w) ^ 2 := by
        apply Finset.sum_congr rfl; intro u _; rw [← Finset.sum_mul, sq]
      have hb : ∑ u : Fin N, ∑ v : Fin N, c v u * (∑ w : Fin N, c v w) =
          ∑ v : Fin N, (∑ w : Fin N, c v w) ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; rw [← Finset.sum_mul, sq]
      rw [ha, hb]; unfold pairInner; ring
    rw [hcalc]
    have hsq_nn : 0 ≤ ∑ u : Fin N, (∑ w : Fin N, c u w) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc_nn : 0 ≤ pairNormSq c := pairNormSq_nonneg c
    nlinarith

/-- Exact quadratic-form identity for `lineLaplacian`:
    `pairInner g (lineLaplacian h) = (1/2) ∑_{y, z} ∑_{w ∉ {y, z}} (g y w - g z w) (h y w - h z w)`
    `= ∑_{y < z} ∑_{w ∉ {y, z}} (g y w - g z w) (h y w - h z w)`. -/
theorem lineLaplacian_quad_eq {N : ℕ} {g h : Fin N → Fin N → ℝ}
    (hg : IsSymZeroDiag g) (hh : IsSymZeroDiag h) :
    pairInner g (lineLaplacian h) =
      (1 / 2 : ℝ) * ∑ y : Fin N, ∑ z : Fin N,
        ∑ w : Fin N, (if y ≠ z ∧ w ≠ y ∧ w ≠ z then (g y w - g z w) * (h y w - h z w) else 0) := by
  -- Expand RHS: note when `w = y` or `w = z` or `y = z`, let's compute the unrestricted sum first!
  -- Unrestricted sum `∑_{y, z, w} (g y w - g z w) (h y w - h z w)`:
  --   = `2 N ∑_{y, w} g y w h y w - 2 ∑_w (∑_y g y w)(∑_z h z w)`!
  -- Now subtract the terms where `y = z` (they are `0`!), where `w = y ≠ z` (`g y y = h y y = 0`, so
  --   `(-g z y)(-h z y) = g z y h z y`, summing over `y ≠ z` to `∑_{y, z} g y z h y z`), and
  --   where `w = z ≠ y` (`g y z h y z`, summing to `∑_{y, z} g y z h y z`)!
  -- Total subtracted = `2 ∑_{y, z} g y z h y z`!
  -- Remaining = `(2 N - 2) ∑_{y, w} g y w h y w - 2 ∑_w (∑_y g w y)(∑_z h w z)`!
  -- Dividing by `2` gives `(N - 1) ∑ g h - ∑_w (row g w)(row h w) = pairInner g (lineLaplacian h)`!
  have hunr : ∑ y : Fin N, ∑ z : Fin N, ∑ w : Fin N, (g y w - g z w) * (h y w - h z w) =
      2 * (N : ℝ) * (∑ y : Fin N, ∑ w : Fin N, g y w * h y w) -
      2 * ∑ w : Fin N, (∑ y : Fin N, g w y) * (∑ z : Fin N, h w z) := by
    have hexp : ∀ y z w : Fin N, (g y w - g z w) * (h y w - h z w) =
        g y w * h y w + g z w * h z w - g y w * h z w - g z w * h y w := fun _ _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ y : Fin N, ∑ _z : Fin N, ∑ w : Fin N, g y w * h y w =
        (N : ℝ) * ∑ y : Fin N, ∑ w : Fin N, g y w * h y w := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have h2 : ∑ _y : Fin N, ∑ z : Fin N, ∑ w : Fin N, g z w * h z w =
        (N : ℝ) * ∑ z : Fin N, ∑ w : Fin N, g z w * h z w := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ∑ y : Fin N, ∑ z : Fin N, ∑ w : Fin N, g y w * h z w =
        ∑ w : Fin N, (∑ y : Fin N, g w y) * (∑ z : Fin N, h w z) := by
      calc ∑ y : Fin N, ∑ z : Fin N, ∑ w : Fin N, g y w * h z w
          = ∑ y : Fin N, ∑ w : Fin N, ∑ z : Fin N, g y w * h z w :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w : Fin N, ∑ y : Fin N, ∑ z : Fin N, g y w * h z w := Finset.sum_comm
        _ = ∑ w : Fin N, (∑ y : Fin N, g w y) * (∑ z : Fin N, h w z) := by
            apply Finset.sum_congr rfl; intro w _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro z _
            rw [hg.1 y w, hh.1 z w]
    have h4 : ∑ y : Fin N, ∑ z : Fin N, ∑ w : Fin N, g z w * h y w =
        ∑ w : Fin N, (∑ y : Fin N, g w y) * (∑ z : Fin N, h w z) := by
      calc ∑ y : Fin N, ∑ z : Fin N, ∑ w : Fin N, g z w * h y w
          = ∑ z : Fin N, ∑ y : Fin N, ∑ w : Fin N, g z w * h y w := Finset.sum_comm
        _ = ∑ w : Fin N, (∑ y : Fin N, g w y) * (∑ z : Fin N, h w z) := h3
    rw [h1, h2, h3, h4]; ring
  have hdiff : ∀ y z w : Fin N,
      (if y ≠ z ∧ w ≠ y ∧ w ≠ z then (g y w - g z w) * (h y w - h z w) else 0) =
      (g y w - g z w) * (h y w - h z w) -
      (if w = y then g z y * h z y else 0) -
      (if w = z then g y z * h y z else 0) := by
    intro y z w
    by_cases hyz : y = z
    · subst hyz
      by_cases hwy : w = y
      · rcases hwy.symm with rfl; simp [hg.2, hh.2]
      · simp [hwy]
    · by_cases hwy : w = y
      · rw [hwy]; simp [hyz, hg.2, hh.2]
      · by_cases hwz : w = z
        · rw [hwz]; simp [hyz, Ne.symm hyz, hg.2, hh.2]
        · simp [hyz, hwy, hwz]
  simp_rw [hdiff, Finset.sum_sub_distrib]
  have hwy_sum : ∑ y : Fin N, ∑ z : Fin N, ∑ w : Fin N, (if w = y then g z y * h z y else 0) =
      ∑ y : Fin N, ∑ z : Fin N, g y z * h y z := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_comm
  have hwz_sum : ∑ y : Fin N, ∑ z : Fin N, ∑ w : Fin N, (if w = z then g y z * h y z else 0) =
      ∑ y : Fin N, ∑ z : Fin N, g y z * h y z := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hunr, hwy_sum, hwz_sum]
  -- Now evaluate LHS `pairInner g (lineLaplacian h)` directly!
  unfold pairInner
  have hlhs : ∑ u : Fin N, ∑ v : Fin N, g u v * lineLaplacian h u v =
      (2 * (N : ℝ) - 2) * (∑ u : Fin N, ∑ v : Fin N, g u v * h u v) -
      2 * ∑ w : Fin N, (∑ u : Fin N, g w u) * (∑ v : Fin N, h w v) := by
    have ht : ∀ u v : Fin N, g u v * lineLaplacian h u v =
        (2 * (N : ℝ) - 2) * (g u v * h u v) -
        g u v * (∑ w : Fin N, h u w) - g v u * (∑ w : Fin N, h v w) := by
      intro u v; unfold lineLaplacian; split_ifs with h
      · subst h; rw [hg.2]; ring
      · rw [hg.1 u v]; ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ha : ∑ u : Fin N, ∑ v : Fin N, g u v * (∑ w : Fin N, h u w) =
        ∑ u : Fin N, (∑ v : Fin N, g u v) * (∑ w : Fin N, h u w) :=
      Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
    have hb : ∑ u : Fin N, ∑ v : Fin N, g v u * (∑ w : Fin N, h v w) =
        ∑ v : Fin N, (∑ u : Fin N, g v u) * (∑ w : Fin N, h v w) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
    rw [ha, hb]; ring
  rw [hlhs]; ring

/-- Ordered-pair version (`y < z`) of `lineLaplacian_quad_eq`. -/
lemma lineLaplacian_quad_eq_lt {N : ℕ} {g h : Fin N → Fin N → ℝ}
    (hg : IsSymZeroDiag g) (hh : IsSymZeroDiag h) :
    pairInner g (lineLaplacian h) =
      ∑ y : Fin N, ∑ z : Fin N,
        if y < z then
          ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then (g y w - g z w) * (h y w - h z w) else 0)
        else 0 := by
  rw [lineLaplacian_quad_eq hg hh]
  set f : Fin N → Fin N → ℝ := fun y z =>
    ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then (g y w - g z w) * (h y w - h z w) else 0)
  have hfsymm : ∀ y z, f y z = f z y := fun y z => by
    dsimp only [f]
    apply Finset.sum_congr rfl; intro w _
    by_cases h1 : w ≠ y ∧ w ≠ z
    · have h2 : w ≠ z ∧ w ≠ y := ⟨h1.2, h1.1⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]; ring
    · have h2 : ¬(w ≠ z ∧ w ≠ y) := fun h => h1 ⟨h.2, h.1⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  have hrhs : ∑ y : Fin N, ∑ z : Fin N,
      ∑ w : Fin N, (if y ≠ z ∧ w ≠ y ∧ w ≠ z then (g y w - g z w) * (h y w - h z w) else 0) =
      ∑ y : Fin N, ∑ z : Fin N, (if y ≠ z then f y z else 0) := by
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro z _
    by_cases hyz : y ≠ z
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyz)]; apply Finset.sum_congr rfl; intro w _; simp [hyz]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyz)]; apply Finset.sum_eq_zero; intro w _; simp [hyz]
  rw [hrhs]
  have hsplit : ∀ y z : Fin N, (if y ≠ z then f y z else 0) =
      (if y < z then f y z else 0) + (if z < y then f z y else 0) := by
    intro y z
    rcases lt_trichotomy y z with hlt | rfl | hgt
    · simp [ne_of_lt hlt, hlt, not_lt_of_gt hlt]
    · simp
    · simp [ne_of_gt hgt, hgt, not_lt_of_gt hgt, hfsymm y z]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : ∑ y : Fin N, ∑ z : Fin N, (if z < y then f z y else 0) =
      ∑ y : Fin N, ∑ z : Fin N, (if y < z then f y z else 0) := Finset.sum_comm
  rw [hswap]; ring

/-- **Lemma A.3(ii):** Exact move-list drift identity and square bound in ANY
    `ReversibleSwitchSystem` (hence simultaneously in `Ω_i(N)` and `Ω^{reg}_{I,q}(N)`!):
    For any symmetric zero-diagonal `g`, writing `F(ω) = pairInner g (S.A ω)`:
    1. `∑_{y < z} ∑_m r_m(ω) (F(ω) - F(target_m(ω))) = pairInner g (lineLaplacian (S.A ω))`.
    2. `∑_{y < z} ∑_m r_m(ω) (F(ω) - F(target_m(ω)))^2 ≤
          4 ∑_{y < z} ∑_{w ∉ {y, z}} (g y w - g z w)^2 (A_{yw} + A_{zw})`. -/
theorem lemma_A3_move_identities {N : ℕ} {Ω : Type*} [Fintype Ω]
    (S : ReversibleSwitchSystem N Ω) {g : Fin N → Fin N → ℝ} (hg : IsSymZeroDiag g) (ω : Ω) :
    let F : Ω → ℝ := fun τ => pairInner g (S.A τ)
    (∑ y : Fin N, ∑ z : Fin N,
      if hyz : y < z then
        ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m))
      else 0) = pairInner g (lineLaplacian (S.A ω)) ∧
    (∑ y : Fin N, ∑ z : Fin N,
      if hyz : y < z then
        ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) ^ 2
      else 0) ≤
      4 * ∑ y : Fin N, ∑ z : Fin N,
        if y < z then
          ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
            (g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w) else 0)
        else 0 := by
  intro F
  -- First compute `F ω - F (S.target ω y z hyz m)` for any positive-rate move `m`:
  have hdiff : ∀ (y z : Fin N) (hyz : y < z) (m : S.MoveIdx),
      0 < S.rate ω y z hyz m →
      F ω - F (S.target ω y z hyz m) =
        ∑ w ∈ S.flipped ω y z hyz m, (g y w - g z w) * (S.A ω y w - S.A ω z w) := by
    intro y z hyz m hr
    dsimp only [F, pairInner]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    have hW := S.flipped_active ω y z hyz m hr
    have hnot_y : y ∉ S.flipped ω y z hyz m := fun h => (hW y h).1 rfl
    have hnot_z : z ∉ S.flipped ω y z hyz m := fun h => (hW z h).2.1 rfl
    have hne_yz : y ≠ z := ne_of_lt hyz
    have hterm : ∀ a b : Fin N,
        g a b * (S.A ω a b - S.A (S.target ω y z hyz m) a b) =
        (if a = y ∧ b ∈ S.flipped ω y z hyz m then g y b * (S.A ω y b - S.A ω z b) else 0) +
        (if b = y ∧ a ∈ S.flipped ω y z hyz m then g y a * (S.A ω y a - S.A ω z a) else 0) +
        (if a = z ∧ b ∈ S.flipped ω y z hyz m then g z b * (S.A ω z b - S.A ω y b) else 0) +
        (if b = z ∧ a ∈ S.flipped ω y z hyz m then g z a * (S.A ω z a - S.A ω y a) else 0) := by
      intro a b
      rw [S.target_A ω y z hyz m hr a b]
      by_cases hay : a = y
      · rcases hay.symm with rfl
        by_cases hbW : b ∈ S.flipped ω y z hyz m
        · simp [hbW, hnot_y, hne_yz]
        · simp [hbW, hnot_y, hne_yz]
      · by_cases haz : a = z
        · rcases haz.symm with rfl
          by_cases hbW : b ∈ S.flipped ω y z hyz m
          · simp [hbW, hnot_z, hne_yz.symm]
          · simp [hbW, hnot_z, hne_yz.symm]
        · by_cases hby : b = y
          · rcases hby.symm with rfl
            by_cases haW : a ∈ S.flipped ω y z hyz m
            · simp [haW, hnot_y, hne_yz, hg.1 a y, S.A_symm ω a y]
            · simp [haW, hnot_y, hne_yz]
          · by_cases hbz : b = z
            · rcases hbz.symm with rfl
              by_cases haW : a ∈ S.flipped ω y z hyz m
              · simp [haW, hnot_z, hne_yz.symm, hg.1 a z, S.A_symm ω a z]
              · simp [haW, hnot_z, hne_yz.symm]
            · simp [hay, haz, hby, hbz]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : ∑ a : Fin N, ∑ b : Fin N,
        (if a = y ∧ b ∈ S.flipped ω y z hyz m then g y b * (S.A ω y b - S.A ω z b) else 0) =
        ∑ w ∈ S.flipped ω y z hyz m, g y w * (S.A ω y w - S.A ω z w) := by
      rw [Finset.sum_eq_single y]
      · simp [Finset.sum_ite_mem]
      · intro a _ hne; apply Finset.sum_eq_zero; intro b _; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hs2 : ∑ a : Fin N, ∑ b : Fin N,
        (if b = y ∧ a ∈ S.flipped ω y z hyz m then g y a * (S.A ω y a - S.A ω z a) else 0) =
        ∑ w ∈ S.flipped ω y z hyz m, g y w * (S.A ω y w - S.A ω z w) := by
      rw [Finset.sum_comm, Finset.sum_eq_single y]
      · simp [Finset.sum_ite_mem]
      · intro b _ hne; apply Finset.sum_eq_zero; intro a _; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hs3 : ∑ a : Fin N, ∑ b : Fin N,
        (if a = z ∧ b ∈ S.flipped ω y z hyz m then g z b * (S.A ω z b - S.A ω y b) else 0) =
        ∑ w ∈ S.flipped ω y z hyz m, g z w * (S.A ω z w - S.A ω y w) := by
      rw [Finset.sum_eq_single z]
      · simp [Finset.sum_ite_mem]
      · intro a _ hne; apply Finset.sum_eq_zero; intro b _; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hs4 : ∑ a : Fin N, ∑ b : Fin N,
        (if b = z ∧ a ∈ S.flipped ω y z hyz m then g z a * (S.A ω z a - S.A ω y a) else 0) =
        ∑ w ∈ S.flipped ω y z hyz m, g z w * (S.A ω z w - S.A ω y w) := by
      rw [Finset.sum_comm, Finset.sum_eq_single z]
      · simp [Finset.sum_ite_mem]
      · intro b _ hne; apply Finset.sum_eq_zero; intro a _; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs1, hs2, hs3, hs4]
    have hcomb : (∑ w ∈ S.flipped ω y z hyz m, g y w * (S.A ω y w - S.A ω z w)) +
        (∑ w ∈ S.flipped ω y z hyz m, g z w * (S.A ω z w - S.A ω y w)) =
        ∑ w ∈ S.flipped ω y z hyz m, (g y w - g z w) * (S.A ω y w - S.A ω z w) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro w _; ring
    linarith
  have hA_sym : IsSymZeroDiag (S.A ω) := ⟨S.A_symm ω, S.A_diag ω⟩
  constructor
  · -- Identity 1: `∑ r_m D_m F = pairInner g (lineLaplacian (S.A ω))`
    rw [lineLaplacian_quad_eq_lt hg hA_sym]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro z _
    by_cases hyz : y < z
    · simp only [hyz, ↓reduceDIte, ↓reduceIte]
      have hterm : ∀ m : S.MoveIdx,
          S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) =
          ∑ w : Fin N, (if w ∈ S.flipped ω y z hyz m then S.rate ω y z hyz m else 0) *
            ((g y w - g z w) * (S.A ω y w - S.A ω z w)) := by
        intro m
        by_cases hr : 0 < S.rate ω y z hyz m
        · rw [hdiff y z hyz m hr, Finset.mul_sum]
          have hflt : Finset.univ.filter (fun w => w ∈ S.flipped ω y z hyz m) = S.flipped ω y z hyz m := by
            ext w; simp
          simp only [ite_mul, zero_mul, ← Finset.sum_filter, hflt]
        · have hr0 : S.rate ω y z hyz m = 0 := le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω y z hyz m)
          simp [hr0]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      rw [← Finset.sum_mul]
      by_cases hw : w ≠ y ∧ w ≠ z
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
        by_cases hA : S.A ω y w = S.A ω z w
        · rw [hA]; ring
        · rw [S.rate_one_endpoint ω y z hyz w hw.1 hw.2 hA, one_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
        have hsum0 : ∑ m : S.MoveIdx, (if w ∈ S.flipped ω y z hyz m then S.rate ω y z hyz m else 0) = 0 := by
          apply Finset.sum_eq_zero; intro m _
          by_cases hr : 0 < S.rate ω y z hyz m
          · have hnot : w ∉ S.flipped ω y z hyz m := fun h =>
              hw ⟨(S.flipped_active ω y z hyz m hr w h).1, (S.flipped_active ω y z hyz m hr w h).2.1⟩
            simp only [hnot, ↓reduceIte]
          · have hr0 : S.rate ω y z hyz m = 0 := le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω y z hyz m)
            simp [hr0]
        rw [hsum0, zero_mul]
    · simp only [hyz, ↓reduceDIte, ↓reduceIte]
  · -- Inequality 2: square bound
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro z _
    by_cases hyz : y < z
    · simp only [hyz, ↓reduceDIte, ↓reduceIte]
      have hmove : ∀ m : S.MoveIdx,
          S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) ^ 2 ≤
          4 * ∑ w : Fin N, (if w ∈ S.flipped ω y z hyz m then S.rate ω y z hyz m else 0) *
            ((g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w)) := by
        intro m
        by_cases hr : 0 < S.rate ω y z hyz m
        · rw [hdiff y z hyz m hr]
          have hcs : (∑ w ∈ S.flipped ω y z hyz m, (g y w - g z w) * (S.A ω y w - S.A ω z w)) ^ 2 ≤
              ((S.flipped ω y z hyz m).card : ℝ) *
                ∑ w ∈ S.flipped ω y z hyz m, ((g y w - g z w) * (S.A ω y w - S.A ω z w)) ^ 2 := by
            have h := Finset.sum_mul_sq_le_sq_mul_sq (S.flipped ω y z hyz m)
              (fun _ => (1 : ℝ)) (fun w => (g y w - g z w) * (S.A ω y w - S.A ω z w))
            simpa using h
          have hcard : ((S.flipped ω y z hyz m).card : ℝ) ≤ 4 := by
            exact_mod_cast S.flipped_card_le ω y z hyz m hr
          have hterm_le : ∑ w ∈ S.flipped ω y z hyz m,
              ((g y w - g z w) * (S.A ω y w - S.A ω z w)) ^ 2 ≤
              ∑ w ∈ S.flipped ω y z hyz m, (g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w) := by
            apply Finset.sum_le_sum; intro w _
            have hA01 : (S.A ω y w - S.A ω z w) ^ 2 ≤ S.A ω y w + S.A ω z w := by
              rcases S.A_zero_one ω y w with h1 | h1 <;> rcases S.A_zero_one ω z w with h2 | h2 <;>
                rw [h1, h2] <;> norm_num
            calc ((g y w - g z w) * (S.A ω y w - S.A ω z w)) ^ 2
                = (g y w - g z w) ^ 2 * (S.A ω y w - S.A ω z w) ^ 2 := by ring
              _ ≤ (g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w) :=
                  mul_le_mul_of_nonneg_left hA01 (sq_nonneg _)
          have hsum_nn : 0 ≤ ∑ w ∈ S.flipped ω y z hyz m,
              ((g y w - g z w) * (S.A ω y w - S.A ω z w)) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h1 : (∑ w ∈ S.flipped ω y z hyz m, (g y w - g z w) * (S.A ω y w - S.A ω z w)) ^ 2 ≤
              4 * ∑ w ∈ S.flipped ω y z hyz m, (g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w) :=
            hcs.trans ((mul_le_mul_of_nonneg_right hcard hsum_nn).trans
              (mul_le_mul_of_nonneg_left hterm_le (by norm_num)))
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hr)
          have hrhs_eq : S.rate ω y z hyz m *
              (4 * ∑ w ∈ S.flipped ω y z hyz m, (g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w)) =
              4 * ∑ w : Fin N, (if w ∈ S.flipped ω y z hyz m then S.rate ω y z hyz m else 0) *
                ((g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w)) := by
            have hflt : Finset.univ.filter (fun w => w ∈ S.flipped ω y z hyz m) = S.flipped ω y z hyz m := by
              ext w; simp
            simp only [ite_mul, zero_mul, ← Finset.sum_filter, hflt, ← Finset.mul_sum]
            ring
          linarith
        · have hr0 : S.rate ω y z hyz m = 0 := le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω y z hyz m)
          simp [hr0]
      calc ∑ m : S.MoveIdx, S.rate ω y z hyz m * (F ω - F (S.target ω y z hyz m)) ^ 2
          ≤ ∑ m : S.MoveIdx, 4 * ∑ w : Fin N,
              (if w ∈ S.flipped ω y z hyz m then S.rate ω y z hyz m else 0) *
                ((g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w)) :=
            Finset.sum_le_sum fun m _ => hmove m
        _ = 4 * ∑ w : Fin N,
              (∑ m : S.MoveIdx, if w ∈ S.flipped ω y z hyz m then S.rate ω y z hyz m else 0) *
                ((g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_mul]
        _ ≤ 4 * ∑ w : Fin N, (if w ≠ y ∧ w ≠ z then
              (g y w - g z w) ^ 2 * (S.A ω y w + S.A ω z w) else 0) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum; intro w _
            by_cases hw : w ≠ y ∧ w ≠ z
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
              by_cases hA : S.A ω y w = S.A ω z w
              · have hsum0 : ∑ m : S.MoveIdx,
                    (if w ∈ S.flipped ω y z hyz m then S.rate ω y z hyz m else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro m _
                  by_cases hr : 0 < S.rate ω y z hyz m
                  · have hnot : w ∉ S.flipped ω y z hyz m := fun h =>
                      (S.flipped_active ω y z hyz m hr w h).2.2 hA
                    simp only [hnot, ↓reduceIte]
                  · have hr0 : S.rate ω y z hyz m = 0 :=
                      le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω y z hyz m)
                    simp [hr0]
                rw [hsum0, zero_mul]
                have hA_nn : 0 ≤ S.A ω y w + S.A ω z w := by
                  rcases S.A_zero_one ω y w with h1 | h1 <;> rcases S.A_zero_one ω z w with h2 | h2 <;>
                    rw [h1, h2] <;> norm_num
                exact mul_nonneg (sq_nonneg _) hA_nn
              · rw [S.rate_one_endpoint ω y z hyz w hw.1 hw.2 hA, one_mul]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
              have hsum0 : ∑ m : S.MoveIdx,
                  (if w ∈ S.flipped ω y z hyz m then S.rate ω y z hyz m else 0) = 0 := by
                apply Finset.sum_eq_zero; intro m _
                by_cases hr : 0 < S.rate ω y z hyz m
                · have hnot : w ∉ S.flipped ω y z hyz m := fun h =>
                    hw ⟨(S.flipped_active ω y z hyz m hr w h).1, (S.flipped_active ω y z hyz m hr w h).2.1⟩
                  simp only [hnot, ↓reduceIte]
                · have hr0 : S.rate ω y z hyz m = 0 :=
                    le_antisymm (le_of_not_gt hr) (S.rate_nonneg ω y z hyz m)
                  simp [hr0]
              rw [hsum0, zero_mul]
    · simp only [hyz, ↓reduceDIte, ↓reduceIte, mul_zero, le_refl]

end StsE2E


