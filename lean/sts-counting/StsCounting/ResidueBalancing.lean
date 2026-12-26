module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Pillar 3: Admissible Residue Arithmetic & Balancing Integrality

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the exact modular arithmetic, block-count conservation, and parity invariants
governing the reserved-set balancing construction in Sections 6.2 and 6.4 of Paper 16:

1. **Admissible order predicate**: `IsAdmissible n ↔ n % 6 = 1 ∨ n % 6 = 3`.
2. **Parity & exact divisibility**: for ALL admissible `n, h` with `h < n` and `N = n - h`:
   - `N` is even (`2 ∣ N`),
   - `6 ∣ n * (n - 1)`, `6 ∣ h * (h - 1)`, and `2 ∣ N * h`,
   - when `h + 1 ≤ N`, `6 ∣ N * (N - 1 - h)` so the target partial packing size
     `I = N * (N - 1 - h) / 6` is an exact natural number without rounding,
   - **exact block-count conservation**:
     `n * (n - 1) / 6 = N * (N - 1 - h) / 6 + N * h / 2 + h * (h - 1) / 6`.
3. **Leave degree parity**: on an even vertex count `N`, every partial Steiner triple system
   gives every vertex an odd leave degree `d_v = (N - 1) - 2 * t_v`, so for any admissible
   (hence odd) target `h`, every degree deviation `d_v - h` is even (`2 ∣ (d_v - h)` in `ℤ`),
   ensuring that `±2` switch transfers never overshoot target degree `h`.
4. **Balancing transfer conservation**: when `∑_v d_v = N * h`, the total positive excess
   equals the total negative deficit, and both are even integers `2r`.
-/

@[expose] public section

namespace StsCounting

open Finset

/-- Admissible Steiner triple system order: `n ≡ 1 or 3 (mod 6)`. -/
def IsAdmissible (n : ℕ) : Prop :=
  n % 6 = 1 ∨ n % 6 = 3

/-- Every admissible order is odd. -/
theorem isAdmissible_odd (n : ℕ) (hn : IsAdmissible n) : n % 2 = 1 := by
  rcases hn with h | h <;> omega

/-- For any admissible order `n`, `6 ∣ n * (n - 1)`. -/
theorem six_dvd_mul_pred_of_admissible (n : ℕ) (hn : IsAdmissible n) :
    6 ∣ n * (n - 1) := by
  rcases hn with h | h
  · obtain ⟨k, hk⟩ : ∃ k, n = 6 * k + 1 := ⟨n / 6, by omega⟩
    refine ⟨k * (6 * k + 1), ?_⟩
    rw [hk]
    have hsub : 6 * k + 1 - 1 = 6 * k := by omega
    rw [hsub]
    ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
    refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
    rw [hk]
    have hsub : 6 * k + 3 - 1 = 6 * k + 2 := by omega
    rw [hsub]
    ring

/-- For any two admissible orders `n > h`, the complement size `N = n - h` is even. -/
theorem complement_even_of_admissible (n h : ℕ) (hn : IsAdmissible n) (hh : IsAdmissible h)
    (hlt : h < n) : 2 ∣ (n - h) := by
  have h1 := isAdmissible_odd n hn
  have h2 := isAdmissible_odd h hh
  omega

/-- Exact divisibility of the cross-block count: `2 ∣ (n - h) * h` for admissible `n > h`. -/
theorem two_dvd_cross_blocks (n h : ℕ) (hn : IsAdmissible n) (hh : IsAdmissible h)
    (hlt : h < n) : 2 ∣ (n - h) * h := by
  obtain ⟨m, hm⟩ := complement_even_of_admissible n h hn hh hlt
  exact ⟨m * h, by rw [hm]; ring⟩

/-- Exact integrality of the partial packing size `I = N * (N - 1 - h) / 6`:
for ALL admissible `n, h` with `2 * h + 1 ≤ n` (so `N = n - h ≥ h + 1`),
`6 ∣ N * (N - 1 - h)`. -/
theorem six_dvd_packing_level_I (n h : ℕ) (hn : IsAdmissible n) (hh : IsAdmissible h)
    (hle : 2 * h + 1 ≤ n) :
    6 ∣ (n - h) * (n - h - 1 - h) := by
  have hN_even : 2 ∣ (n - h) := complement_even_of_admissible n h hn hh (by omega)
  have h1 : 6 ∣ n * (n - 1) := six_dvd_mul_pred_of_admissible n hn
  have h2 : 6 ∣ h * (h - 1) := six_dvd_mul_pred_of_admissible h hh
  have h3 : 6 ∣ 3 * ((n - h) * h) := by
    obtain ⟨m, hm⟩ := hN_even
    exact ⟨m * h, by rw [hm]; ring⟩
  have hid : (n - h) * (n - h - 1 - h) + 3 * ((n - h) * h) + h * (h - 1) = n * (n - 1) := by
    have h1' : 1 ≤ h := by rcases hh with h' | h' <;> omega
    zify [show h ≤ n by omega, show 1 ≤ n by omega, h1',
      show 1 ≤ n - h by omega, show h ≤ n - h - 1 by omega]
    ring
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  refine ⟨a - b - c, ?_⟩
  omega

/-- **Exact block-count conservation**: for ALL admissible `n, h` with `2 * h + 1 ≤ n` and
`N = n - h`, writing `b = n(n-1)/6`, `I = N(N-1-h)/6`, `H = Nh/2`, and `b_h = h(h-1)/6`:
`b = I + H + b_h` holds identically in `ℕ` with exact division. -/
theorem admissible_block_conservation (n h : ℕ) (hn : IsAdmissible n) (hh : IsAdmissible h)
    (hle : 2 * h + 1 ≤ n) :
    n * (n - 1) / 6 =
      (n - h) * (n - h - 1 - h) / 6 + (n - h) * h / 2 + h * (h - 1) / 6 := by
  have h1 := six_dvd_mul_pred_of_admissible n hn
  have h2 := six_dvd_mul_pred_of_admissible h hh
  have h3 := six_dvd_packing_level_I n h hn hh hle
  have h4 := two_dvd_cross_blocks n h hn hh (by omega)
  have hid : (n - h) * (n - h - 1 - h) + 3 * ((n - h) * h) + h * (h - 1) = n * (n - 1) := by
    have h1' : 1 ≤ h := by rcases hh with h' | h' <;> omega
    zify [show h ≤ n by omega, show 1 ≤ n by omega, h1',
      show 1 ≤ n - h by omega, show h ≤ n - h - 1 by omega]
    ring
  omega

/-- **Leave degree parity**: on an even number `N` of vertices, if vertex `v` belongs to `t`
blocks of a partial triple system (covering `2t` incident pairs), its leave degree
`d_v = (N - 1) - 2*t` is odd, hence has the same parity as any admissible `h`, so the
signed deviation `d_v - h` is always even. -/
theorem leave_degree_deviation_even (N h t : ℕ) (hN : 2 ∣ N) (hh : IsAdmissible h)
    (ht : 2 * t ≤ N - 1) (hNpos : 1 ≤ N) :
    (2 : ℤ) ∣ (((N - 1 - 2 * t : ℕ) : ℤ) - (h : ℤ)) := by
  have hodd : h % 2 = 1 := isAdmissible_odd h hh
  omega

/-- **Balancing excess-deficit conservation**: if vertex degrees `d : V → ℤ` sum to `|V| * h`
and every deviation `d v - h` is even, then the total positive excess equals the total negative
deficit, and both are even integers. -/
theorem balancing_excess_eq_deficit {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℤ) (h : ℤ)
    (hsum : ∑ v : V, (d v - h) = 0)
    (heven : ∀ v : V, (2 : ℤ) ∣ (d v - h)) :
    (∑ v ∈ Finset.univ.filter (fun v => h < d v), (d v - h) =
      ∑ v ∈ Finset.univ.filter (fun v => d v < h), (h - d v)) ∧
    ((2 : ℤ) ∣ ∑ v ∈ Finset.univ.filter (fun v => h < d v), (d v - h)) := by
  constructor
  · have hpart : ∑ v : V, (d v - h) =
        (∑ v ∈ Finset.univ.filter (fun v => h < d v), (d v - h)) +
        (∑ v ∈ Finset.univ.filter (fun v => ¬(h < d v)), (d v - h)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => h < d v) _).symm
    have hneg : ∑ v ∈ Finset.univ.filter (fun v => ¬(h < d v)), (d v - h) =
        ∑ v ∈ Finset.univ.filter (fun v => d v < h), (d v - h) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega
      · intro v hv hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hnot
        omega
    have hflip : ∑ v ∈ Finset.univ.filter (fun v => d v < h), (d v - h) =
        - ∑ v ∈ Finset.univ.filter (fun v => d v < h), (h - d v) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  · have hdvd : ∀ s : Finset V, (2 : ℤ) ∣ ∑ v ∈ s, (d v - h) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact Int.dvd_add (heven a) ih
    exact hdvd _

end StsCounting
