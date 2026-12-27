module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Core Definitions for End-to-End Counting of Steiner Triple Systems (`StsE2E.Defs`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Native Mathlib definitions for the full end-to-end formalization of Paper 18 (`v2`), Theorem 1:
- `Triple n`: 3-element subsets of `Fin n`.
- `IsPartialSTS n S`: partial Steiner triple systems (every block has size 3; every distinct pair
  lies in at most 1 block).
- `IsSTS n S`: Steiner triple systems (every block has size 3; every distinct pair lies in
  exactly 1 block).
- `stsCard n`: exact cardinality `|STS(n)|` of labelled Steiner triple systems with unordered blocks.
- `leaveGraph n S`: simple graph of uncovered pairs of a partial STS `S`.
- `linkMatching n S c`: link matching simple graph at point `c`.
- `ReserveSplit` and exact block-count identity `b = I + N * H / 2 + H * (H - 1) / 6`.
- `DenseTriangleDecompProp`: explicit Mathlib `SimpleGraph` statement of the Barber–Kühn–Lo–Osthus
  + Dross dense `K₃`-decomposition theorem (`δ(G) ≥ 0.93 H`).
-/

@[expose] public section

namespace StsE2E

open Finset

/-- A triple on `Fin n`: a 3-element subset of `Fin n`. -/
abbrev Triple (n : ℕ) : Type := { B : Finset (Fin n) // B.card = 3 }

/-- Count of blocks in `S` containing both `u` and `v`. -/
def pairBlockCount {n : ℕ} (S : Finset (Finset (Fin n))) (u v : Fin n) : ℕ :=
  (S.filter (fun B => u ∈ B ∧ v ∈ B)).card

/-- A partial Steiner triple system of order `n`: every block has cardinality 3, and every
    unordered pair of distinct points lies in at most 1 block. -/
def IsPartialSTS (n : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ S, B.card = 3) ∧
  (∀ u v : Fin n, u ≠ v → pairBlockCount S u v ≤ 1)

instance decidableIsPartialSTS (n : ℕ) (S : Finset (Finset (Fin n))) :
    Decidable (IsPartialSTS n S) := by
  unfold IsPartialSTS pairBlockCount
  infer_instance

/-- A Steiner triple system of order `n`: a partial STS in which every pair of distinct points
    lies in exactly 1 block. -/
def IsSTS (n : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  IsPartialSTS n S ∧
  (∀ u v : Fin n, u ≠ v → pairBlockCount S u v = 1)

instance decidableIsSTS (n : ℕ) (S : Finset (Finset (Fin n))) :
    Decidable (IsSTS n S) := by
  unfold IsSTS pairBlockCount
  infer_instance

/-- Exact cardinality `|STS(n)|` of labelled Steiner triple systems on `Fin n` with unordered
    blocks. -/
def stsCard (n : ℕ) : ℕ :=
  Fintype.card { S : Finset (Finset (Fin n)) // IsSTS n S }

/-- Every block of an `IsSTS` has cardinality 3. -/
theorem isSTS_block_card {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {B : Finset (Fin n)} (hB : B ∈ S) : B.card = 3 :=
  hS.1.1 B hB

/-- In a partial STS, any two blocks sharing two distinct points must coincide. -/
theorem isPartialSTS_unique_block {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsPartialSTS n S)
    {u v : Fin n} (huv : u ≠ v) {B₁ B₂ : Finset (Fin n)}
    (hB₁ : B₁ ∈ S) (hu₁ : u ∈ B₁) (hv₁ : v ∈ B₁)
    (hB₂ : B₂ ∈ S) (hu₂ : u ∈ B₂) (hv₂ : v ∈ B₂) :
    B₁ = B₂ := by
  have hle : (S.filter (fun B => u ∈ B ∧ v ∈ B)).card ≤ 1 := hS.2 u v huv
  have h1 : B₁ ∈ S.filter (fun B => u ∈ B ∧ v ∈ B) := Finset.mem_filter.mpr ⟨hB₁, hu₁, hv₁⟩
  have h2 : B₂ ∈ S.filter (fun B => u ∈ B ∧ v ∈ B) := Finset.mem_filter.mpr ⟨hB₂, hu₂, hv₂⟩
  exact Finset.card_le_one.mp hle B₁ h1 B₂ h2

/-- In an STS, every distinct pair `{u, v}` lies in a unique block of `S`. -/
theorem isSTS_existsUnique_block {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S)
    {u v : Fin n} (huv : u ≠ v) :
    ∃! B : Finset (Fin n), B ∈ S ∧ u ∈ B ∧ v ∈ B := by
  have hcard : (S.filter (fun B => u ∈ B ∧ v ∈ B)).card = 1 := hS.2 u v huv
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard
  have hmem : B ∈ S.filter (fun B => u ∈ B ∧ v ∈ B) := by rw [hB]; exact Finset.mem_singleton_self B
  rcases Finset.mem_filter.mp hmem with ⟨hBS, huB, hvB⟩
  refine ⟨B, ⟨hBS, huB, hvB⟩, ?_⟩
  intro B' ⟨hB'S, huB', hvB'⟩
  exact isPartialSTS_unique_block hS.1 huv hB'S huB' hvB' hBS huB hvB

/-- The leave graph of a partial STS `S` on `Fin n`: two distinct points are adjacent iff no block
    of `S` contains both of them. -/
def leaveGraph (n : ℕ) (S : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∀ B ∈ S, ¬(u ∈ B ∧ v ∈ B)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun B hB ⟨hv, hu⟩ => h B hB ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance decidableLeaveGraphAdj (n : ℕ) (S : Finset (Finset (Fin n))) :
    DecidableRel (leaveGraph n S).Adj := fun u v => by
  unfold leaveGraph
  dsimp only
  infer_instance

/-- The leave graph of a complete STS is the empty graph `⊥`. -/
theorem leaveGraph_eq_bot_of_isSTS {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsSTS n S) :
    leaveGraph n S = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro ⟨hne, hno⟩
  obtain ⟨B, ⟨hBS, hu, hv⟩, _⟩ := isSTS_existsUnique_block hS hne
  exact hno B hBS ⟨hu, hv⟩

/-- The link matching graph at point `c` in `S`: two distinct points `u, v ≠ c` are adjacent iff
    `{c, u, v} ∈ S`. -/
def linkMatching (n : ℕ) (S : Finset (Finset (Fin n))) (c : Fin n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u ≠ c ∧ v ≠ c ∧ ({c, u, v} : Finset (Fin n)) ∈ S
  symm := ⟨fun u v ⟨huv, huc, hvc, hmem⟩ => by
    refine ⟨huv.symm, hvc, huc, ?_⟩
    have hset : ({c, v, u} : Finset (Fin n)) = {c, u, v} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rwa [hset]⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance decidableLinkMatchingAdj (n : ℕ) (S : Finset (Finset (Fin n))) (c : Fin n) :
    DecidableRel (linkMatching n S c).Adj := fun u v => by
  unfold linkMatching
  dsimp only
  infer_instance

/-- In a partial STS, every vertex has degree at most `1` in `linkMatching n S c`, and `c` has
    degree `0`. -/
theorem linkMatching_degree_self {n : ℕ} (S : Finset (Finset (Fin n))) (c : Fin n) :
    (linkMatching n S c).degree c = 0 := by
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
  exact hadj.2.1 rfl

theorem linkMatching_unique_neighbor {n : ℕ} {S : Finset (Finset (Fin n))} (hS : IsPartialSTS n S)
    {c u v₁ v₂ : Fin n}
    (h1 : (linkMatching n S c).Adj u v₁)
    (h2 : (linkMatching n S c).Adj u v₂) :
    v₁ = v₂ := by
  rcases h1 with ⟨huv1, huc, hv1c, hm1⟩
  rcases h2 with ⟨huv2, _, hv2c, hm2⟩
  have hBeq : ({c, u, v₁} : Finset (Fin n)) = {c, u, v₂} :=
    isPartialSTS_unique_block hS huc.symm hm1 (by simp) (by simp) hm2 (by simp) (by simp)
  have hv1mem : v₁ ∈ ({c, u, v₂} : Finset (Fin n)) := by
    rw [← hBeq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1mem
  rcases hv1mem with rfl | rfl | rfl
  · exact (hv1c rfl).elim
  · exact (huv1 rfl).elim
  · rfl

/-- Admissibility condition for Steiner triple systems: `n ≡ 1` or `3 (mod 6)`. -/
def IsAdmissible (n : ℕ) : Prop :=
  n % 6 = 1 ∨ n % 6 = 3

/-- Reserve-split parameters `(n, H)`: `n` admissible, `H ≡ 1 (mod 6)`, and `2 * H + 1 ≤ n`
    (ensuring `N = n - H` is even and `I = N * (N - 1 - H) / 6` is well-defined). -/
structure ReserveSplit where
  n : ℕ
  H : ℕ
  hn : IsAdmissible n
  hH_mod : H % 6 = 1
  hH_le : 2 * H + 1 ≤ n

namespace ReserveSplit

/-- Ordinary point count `N = n - H`. -/
def N (r : ReserveSplit) : ℕ := r.n - r.H

/-- Total block count `b = n(n - 1)/6` of an STS of order `n`. -/
def b (r : ReserveSplit) : ℕ := r.n * (r.n - 1) / 6

/-- Ordinary packing block count `I = N(N - 1 - H)/6` leaving an `H`-regular graph on `N` points. -/
def I (r : ReserveSplit) : ℕ := r.N * (r.N - 1 - r.H) / 6

/-- `N = n - H` is even whenever `n ≡ 1, 3 (mod 6)` and `H ≡ 1 (mod 6)`. -/
theorem even_N (r : ReserveSplit) : 2 ∣ r.N := by
  have h1 := r.hn
  have h2 := r.hH_mod
  have h3 := r.hH_le
  unfold N IsAdmissible at *
  omega

/-- `6 ∣ n(n - 1)` for every admissible `n`. -/
theorem six_dvd_n_mul_pred (r : ReserveSplit) : 6 ∣ r.n * (r.n - 1) := by
  rcases r.hn with h | h
  · obtain ⟨k, hk⟩ : ∃ k, r.n = 6 * k + 1 := ⟨r.n / 6, by omega⟩
    refine ⟨k * (6 * k + 1), ?_⟩
    rw [hk]; have : 6 * k + 1 - 1 = 6 * k := by omega
    rw [this]; ring
  · obtain ⟨k, hk⟩ : ∃ k, r.n = 6 * k + 3 := ⟨r.n / 6, by omega⟩
    refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
    rw [hk]; have : 6 * k + 3 - 1 = 6 * k + 2 := by omega
    rw [this]; ring

/-- `6 ∣ H(H - 1)` for `H ≡ 1 (mod 6)`. -/
theorem six_dvd_H_mul_pred (r : ReserveSplit) : 6 ∣ r.H * (r.H - 1) := by
  have hH_mod := r.hH_mod
  obtain ⟨k, hk⟩ : ∃ k, r.H = 6 * k + 1 := ⟨r.H / 6, by omega⟩
  refine ⟨k * (6 * k + 1), ?_⟩
  rw [hk]; have : 6 * k + 1 - 1 = 6 * k := by omega
  rw [this]; ring

/-- `6 ∣ N(N - 1 - H)` for valid reserve splits. -/
theorem six_dvd_I_num (r : ReserveSplit) : 6 ∣ r.N * (r.N - 1 - r.H) := by
  have hH_le := r.hH_le
  have hH_mod := r.hH_mod
  unfold N
  rcases r.hn with hn1 | hn3
  · obtain ⟨k, hk⟩ : ∃ k, r.n - r.H = 6 * k := ⟨(r.n - r.H) / 6, by omega⟩
    refine ⟨k * (r.n - r.H - 1 - r.H), ?_⟩
    rw [hk]; ring
  · obtain ⟨k, hk⟩ : ∃ k, r.n - r.H = 6 * k + 2 := ⟨(r.n - r.H) / 6, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, r.H = 6 * m + 1 := ⟨r.H / 6, by omega⟩
    have hkm : m ≤ k := by omega
    refine ⟨(3 * k + 1) * (2 * (k - m)), ?_⟩
    have hsub : r.n - r.H - 1 - r.H = 6 * (k - m) := by omega
    rw [hsub, hk]; ring

/-- Exact block-count decomposition `b = I + N * H / 2 + H * (H - 1) / 6`. -/
theorem block_count_identity (r : ReserveSplit) :
    r.b = r.I + r.N * r.H / 2 + r.H * (r.H - 1) / 6 := by
  have h6b := r.six_dvd_n_mul_pred
  have h6I := r.six_dvd_I_num
  have h6H := r.six_dvd_H_mul_pred
  have h2N := r.even_N
  have h2NH : 2 ∣ r.N * r.H := dvd_mul_of_dvd_left h2N r.H
  have hmul : 6 * r.b = 6 * (r.I + r.N * r.H / 2 + r.H * (r.H - 1) / 6) := by
    unfold b I
    have hb : 6 * (r.n * (r.n - 1) / 6) = r.n * (r.n - 1) := Nat.mul_div_cancel' h6b
    have hI : 6 * (r.N * (r.N - 1 - r.H) / 6) = r.N * (r.N - 1 - r.H) := Nat.mul_div_cancel' h6I
    have hH : 6 * (r.H * (r.H - 1) / 6) = r.H * (r.H - 1) := Nat.mul_div_cancel' h6H
    have hNH : 2 * (r.N * r.H / 2) = r.N * r.H := Nat.mul_div_cancel' h2NH
    have hNH6 : 6 * (r.N * r.H / 2) = 3 * (r.N * r.H) := by omega
    rw [hb, mul_add, mul_add, hI, hNH6, hH]
    have hle : 2 * r.H + 1 ≤ r.n := r.hH_le
    have hHmod : r.H % 6 = 1 := r.hH_mod
    have hN_def : r.N = r.n - r.H := rfl
    have h1n : 1 ≤ r.n := by omega
    have h1H : 1 ≤ r.H := by omega
    have hHN : r.H + 1 ≤ r.N := by omega
    have hsubH : ((r.H - 1 : ℕ) : ℤ) = (r.H : ℤ) - 1 := by omega
    have hsubn : ((r.n - 1 : ℕ) : ℤ) = (r.n : ℤ) - 1 := by omega
    have hNz : (r.N : ℤ) = (r.n : ℤ) - (r.H : ℤ) := by omega
    have hsubI : ((r.N - 1 - r.H : ℕ) : ℤ) = (r.N : ℤ) - 1 - (r.H : ℤ) := by omega
    zify
    rw [hsubH, hsubn, hsubI, hNz]
    ring
  omega

end ReserveSplit

/-- A finite simple graph `G` is `K₃`-divisible if every vertex has even degree and the total
    number of edges is divisible by `3`. -/
def IsK3Divisible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v : V, Even (G.degree v)) ∧ 3 ∣ G.edgeFinset.card

/-- A simple graph `G` on `Fin n` admits a `K₃`-decomposition if there is a partial STS `T`
    whose covered pairs are precisely the edges of `G`. -/
def HasK3Decomposition {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ T : Finset (Finset (Fin n)),
    IsPartialSTS n T ∧
    ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ pairBlockCount T u v = 1)

/-- Explicit Mathlib `SimpleGraph` statement of the Barber–Kühn–Lo–Osthus + Dross dense triangle
    decomposition theorem (`δ(G) ≥ 0.93 H`), to be taken as the sole external hypothesis for the
    lower bound of Theorem 1 (or proved in a subsequent milestone). -/
def DenseTriangleDecompProp : Prop :=
  ∃ H₀ : ℕ, ∀ (H : ℕ), H₀ ≤ H →
    ∀ (G : SimpleGraph (Fin H)) [DecidableRel G.Adj],
      IsK3Divisible G →
      (∀ v : Fin H, (93 : ℝ) / 100 * (H : ℝ) ≤ (G.degree v : ℝ)) →
      HasK3Decomposition G

end StsE2E
