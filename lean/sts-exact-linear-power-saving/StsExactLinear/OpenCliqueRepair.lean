module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Pillar 5: Open-Clique Reserve Repair Combinatorics & Quantitative Budgets

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formalizes the finite combinatorial pigeonhole, quantitative helper-margin, operation/deficit
accounting, and reserve-completion divisibility backbone of the deterministic open-clique repair
lemma (Section on open-clique repair in Paper 18):

1. **Majority pairing theorem** (`majority_pairing_contains_internal_pair`): in any perfect pairing
   (fixed-point-free involution `mate`) of a finite endpoint set `E`, any subset `P ⊆ E` with
   `2 |P| > |E|` contains a mated pair `{p, mate p} ⊆ P`.
2. **Asymmetric bad-avoidance pairing theorem** (`asymmetric_pairing_escapes_bad`): if `P, B ⊆ E`
   are disjoint with `|P| > |B|`, then some `p ∈ P` is mated to an endpoint outside `B` (used in
   the Phase 2 deficit-reduction switch).
3. **Explicit quantitative margins for Phases 1 and 2** (`repair_phase1_cleaning_margin`,
   `repair_phase2_pair_margin`): proves `2 |P| > |E|` directly under explicit quantitative
   thresholds (`H ≥ 1000`, `s ≤ H / 100`, `d ≤ H / 100`).
4. **Explicit helper-retirement arithmetic** (`repair_explicit_operation_and_deficit_budget`):
   taking the paper's operation (`ops ≤ 3m + 2m + 25m`) and total-deficit (`defTotal ≤ 22m`)
   counts as explicit inputs, under `m ≤ H^2 / 25000`, `s^2 ≥ m + H`, and `H ≥ 1000`, verifies
   `ops ≤ 30 m`, `defTotal ≤ 22 m`, and that at most `H / 10` helpers ever retire at threshold
   `10 s`.
5. **Reserve-clique completion divisibility** (`reserve_completion_divisibility`): for admissible
   `n ≡ 1, 3 (mod 6)` and any packing of `i` triangles whose uncovered edges all lie inside `R`,
   the remaining edge count `e_R = n(n - 1)/2 - 3i` is divisible by `3`.
-/

@[expose] public section

namespace StsExactLinear

open Finset

/-- Majority pairing lemma: if `mate` is a fixed-point-free involution on a finite set `E` and
    `P ⊆ E` satisfies `2 |P| > |E|`, then some `p ∈ P` has `mate p ∈ P` (with `mate p ≠ p`). -/
theorem majority_pairing_contains_internal_pair {V : Type*} [DecidableEq V]
    (E P : Finset V) (mate : V → V)
    (hSub : P ⊆ E)
    (hMap : ∀ x ∈ E, mate x ∈ E)
    (hInvol : ∀ x ∈ E, mate (mate x) = x)
    (hNoFix : ∀ x ∈ E, mate x ≠ x)
    (hMaj : E.card < 2 * P.card) :
    ∃ p ∈ P, mate p ∈ P ∧ mate p ≠ p := by
  by_contra h
  push Not at h
  have hdisj : Disjoint P (P.image mate) := by
    rw [Finset.disjoint_left]
    intro x hxP hxIm
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hxIm
    exact hNoFix p (hSub hpP) (h p hpP hxP)
  have himSub : P.image mate ⊆ E := by
    intro x hx
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hx
    exact hMap p (hSub hpP)
  have hInj : Set.InjOn mate (P : Set V) := by
    intro a ha b hb hab
    have haE := hSub ha
    have hbE := hSub hb
    calc
      a = mate (mate a) := (hInvol a haE).symm
      _ = mate (mate b) := by rw [hab]
      _ = b := hInvol b hbE
  have himCard : (P.image mate).card = P.card := Finset.card_image_of_injOn hInj
  have hunionSub : P ∪ P.image mate ⊆ E := Finset.union_subset hSub himSub
  have hle : (P ∪ P.image mate).card ≤ E.card := Finset.card_le_card hunionSub
  rw [Finset.card_union_of_disjoint hdisj, himCard] at hle
  omega

/-- Asymmetric pairing lemma (Phase 2 deficit step): if `mate` is an involution on `E` and
    `P, B ⊆ E` satisfy `|B| < |P|`, then some `p ∈ P` satisfies `mate p ∈ E \ B`. -/
theorem asymmetric_pairing_escapes_bad {V : Type*} [DecidableEq V]
    (E P B : Finset V) (mate : V → V)
    (hPsub : P ⊆ E)
    (hMap : ∀ x ∈ E, mate x ∈ E)
    (hInvol : ∀ x ∈ E, mate (mate x) = x)
    (hCard : B.card < P.card) :
    ∃ p ∈ P, mate p ∈ E \ B := by
  by_contra h
  push Not at h
  have himSub : P.image mate ⊆ B := by
    intro x hx
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hx
    have hmemE : mate p ∈ E := hMap p (hPsub hpP)
    have hnot : mate p ∉ E \ B := h p hpP
    simp only [Finset.mem_sdiff, hmemE, true_and, not_not] at hnot
    exact hnot
  have hInj : Set.InjOn mate (P : Set V) := by
    intro a ha b hb hab
    calc
      a = mate (mate a) := (hInvol a (hPsub ha)).symm
      _ = mate (mate b) := by rw [hab]
      _ = b := hInvol b (hPsub hb)
  have hle : P.card ≤ B.card := by
    rw [← Finset.card_image_of_injOn hInj]
    exact Finset.card_le_card himSub
  omega

/-- Explicit quantitative majority margin for Phase 1 cleaning switches:
    with `|T| = H/5`, `s ≤ H/100`, `d ≤ H/100`, `H ≥ 1000`, `|P| ≥ H - |T| - 22s - d - 2` and
    `|E| ≤ H + d` force `2|P| > |E|`. -/
theorem repair_phase1_cleaning_margin (H Tcard s d Pcard Ecard : ℕ)
    (hH : 1000 ≤ H) (hT : 5 * Tcard ≤ H)
    (hs : 100 * s ≤ H) (hd : 100 * d ≤ H)
    (hP : H ≤ Pcard + Tcard + 22 * s + d + 2)
    (hE : Ecard ≤ H + d) :
    Ecard < 2 * Pcard := by
  omega

/-- Explicit quantitative majority margin for Phase 2 cross-edge elimination switches:
    with `s ≤ H/100`, `d ≤ H/100`, `H ≥ 1000`, `|P| ≥ H - 32s - d - 4` and `|E| ≤ H + s + d`
    force `2|P| > |E|`. -/
theorem repair_phase2_pair_margin (H s d Pcard Ecard : ℕ)
    (hH : 1000 ≤ H) (hs : 100 * s ≤ H) (hd : 100 * d ≤ H)
    (hP : H ≤ Pcard + 32 * s + d + 4)
    (hE : Ecard ≤ H + s + d) :
    Ecard < 2 * Pcard := by
  omega

/-- Explicit helper-retirement arithmetic taking the paper's operation (`ops ≤ 3m + 2m + 25m`)
    and total-deficit (`defTotal ≤ 22m`) counts as inputs: under `m ≤ H^2 / 25000`,
    `s^2 ≥ m + H`, and `H ≥ 1000`, confirms `ops ≤ 30m`, `defTotal ≤ 22m`, and that at most
    `H / 10` helpers ever retire at deficit threshold `10s`. -/
theorem repair_explicit_operation_and_deficit_budget (H m s ops defTotal retired : ℕ)
    (hH : 1000 ≤ H)
    (hm : 25000 * m ≤ H * H)
    (hs_lb : m + H ≤ s * s)
    (hops : ops ≤ 3 * m + 2 * m + 25 * m)
    (hdef : defTotal ≤ 22 * m)
    (hret : retired * (10 * s) ≤ defTotal) :
    ops ≤ 30 * m ∧ defTotal ≤ 22 * m ∧ 10 * retired ≤ H := by
  refine ⟨by omega, hdef, ?_⟩
  have h1 : 10 * retired * (10 * s) ≤ 220 * m := by
    calc
      10 * retired * (10 * s) = 10 * (retired * (10 * s)) := by ring
      _ ≤ 10 * defTotal := Nat.mul_le_mul_left 10 hret
      _ ≤ 10 * (22 * m) := Nat.mul_le_mul_left 10 hdef
      _ = 220 * m := by ring
  have h2 : (10 * retired) ^ 2 * (100 * (m + H)) ≤ (220 * m) ^ 2 := by
    calc
      (10 * retired) ^ 2 * (100 * (m + H))
          ≤ (10 * retired) ^ 2 * (100 * (s * s)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 100 hs_lb)
      _ = (10 * retired * (10 * s)) ^ 2 := by ring
      _ ≤ (220 * m) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (220 * m) ^ 2 ≤ H ^ 2 * (100 * (m + H)) := by
    have h25 : 484 * m ≤ 25000 * m := by omega
    nlinarith
  have h4 : (10 * retired) ^ 2 * (100 * (m + H)) ≤ H ^ 2 * (100 * (m + H)) := h2.trans h3
  have hpos : 0 < 100 * (m + H) := by omega
  have hsq : (10 * retired) ^ 2 ≤ H ^ 2 := Nat.le_of_mul_le_mul_right h4 hpos
  nlinarith

/-- Divisibility of the remaining reserve-clique edge count: for any admissible order
    `n ≡ 1 or 3 (mod 6)` and any packing of `i` edge-disjoint triangles (`3i ≤ n(n-1)/2`),
    the remaining edge count `e_R = n(n - 1)/2 - 3i` is divisible by `3`. -/
theorem reserve_completion_divisibility (n i : ℕ) (hn : n % 6 = 1 ∨ n % 6 = 3)
    (hi : 3 * i ≤ n * (n - 1) / 2) :
    3 ∣ (n * (n - 1) / 2 - 3 * i) := by
  have h6 : 6 ∣ n * (n - 1) := by
    rcases hn with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 1 := ⟨n / 6, by omega⟩
      refine ⟨k * (6 * k + 1), ?_⟩
      have hsub : 6 * k + 1 - 1 = 6 * k := by omega
      rw [hsub]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
      refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
      have hsub : 6 * k + 3 - 1 = 6 * k + 2 := by omega
      rw [hsub]; ring
  obtain ⟨b, hb⟩ := h6
  have hhalf : n * (n - 1) / 2 = 3 * b := by
    rw [hb]
    have : 6 * b = 2 * (3 * b) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  rw [hhalf]
  have hle : i ≤ b := by omega
  refine ⟨b - i, ?_⟩
  omega

/-- Lemma 7.1. Given the local charges, bound every prefix of the two phases.
    Here inc counts positive increases in the total deficit, excluding transfers. -/
theorem repair_prefix_budget (m primary clean pairs transfers inc : ℕ)
    (hp : primary ≤ m) (hc : clean ≤ 2 * primary) (he : pairs ≤ m)
    (hi : inc ≤ 2 * primary + 6 * clean + 8 * pairs) (ht : transfers ≤ inc) :
    inc ≤ 22 * m ∧ primary + 2 * clean + 3 * pairs + transfers ≤ 30 * m := by
  omega

end StsExactLinear
