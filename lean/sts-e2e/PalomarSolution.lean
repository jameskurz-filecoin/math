module

public import StsE2E.OpenCliqueRepair
public import StsE2E.SparseCoarseRatio
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import StsE2E.FiniteAssembly
import StsE2E.ReserveDeficit
import StsE2E.WeightedDeletion
import StsE2E.SparseCoarseRatioMain

/-!
# Palomar Solution for the finite and conditional results of Paper 18

This specification uses the existing packing, repair and LP definitions.
DenseTriangleDecompProp is the explicit BKLO–Dross literature hypothesis.
SectionEstimates records open internal estimates for packing levels,
pinning and completion. The final two results are conditional reductions.
-/

@[expose] public section
namespace StsE2E.Palomar
open Finset Real Stirling
noncomputable section

def degreeFibre {N I : ℕ} (d : Fin N → ℕ) : Finset (PackingLevel N I) :=
  univ.filter fun P => ∀ v, (leaveGraph N P.val).degree v = d v

def balanceList {N : ℕ} (d : Fin N → ℕ) (x y : Fin N) (v : Fin N) :=
  if v = x then d x - 2 else if v = y then d y + 2 else d v

def cyclicPacking (N : ℕ) [NeZero N] : Finset (Finset (Fin N)) :=
  univ.filter fun B => B.card = 3 ∧ ∑ a ∈ B, a = 0

def packingCapacity (N : ℕ) : ℝ := N * ((N : ℝ) - 1) / 6

def packingDensity (N i : ℕ) : ℝ :=
  ((N * (N - 1) - 6 * i : ℕ) : ℝ) / (N * ((N : ℝ) - 1))

def tripleScale (N : ℕ) : ℝ := N * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6

def levelRatio (N i : ℕ) : ℝ :=
  ((i + 1 : ℕ) : ℝ) * packingCount N (i + 1) /
    ((packingCount N i : ℝ) * (tripleScale N * packingDensity N i ^ 3))

def packingBaseline (N i : ℕ) : ℝ :=
  i * log (tripleScale N) - log (Nat.factorial i) +
    3 * (log (Gamma (packingCapacity N + 1)) -
      log (Gamma (packingCapacity N - i + 1)) - i * log (packingCapacity N))

def pinnedFamily (N I H k : ℕ) : Finset (PackingLevel N I) :=
  univ.filter fun P => ∀ v : Fin N, v.val < k → (leaveGraph N P.val).degree v = H

def pinMass (N I H k : ℕ) : ℝ :=
  ((pinnedFamily N I H (k+1)).card : ℝ) / (pinnedFamily N I H k).card

def regularCount (N I H : ℕ) : ℕ := Fintype.card (ColoredRegularConfig N I H 0)

def pinCentre (H : ℕ) : ℝ := log (2 / √(2 * π * H))

def logPrimitive (x : ℝ) : ℝ := x * log x - x

def shiftedBaseline (N H I : ℝ) : ℝ :=
  I * (log (N - 2) - 2 + log (N - 1) - log (N - 1 - H)) +
    N * H / 2 * (log (N - 1) - 2) + N * log 2

def enumerationCentre (n : ℕ) : ℝ :=
  (n : ℝ) * (n - 1 : ℝ) / 6 * (log n - 2) + (1 / 12 + log 2 / 2) * n

def ledgerError (N H I : ℕ) : ℝ :=
  2 + log I / 2 + 3 * (log ((N : ℝ) - 1) - log H) + N * (1 / (12 * (H : ℝ))) +
    7 * (H : ℝ) ^ 2 + |(H : ℝ) * (H - 1 : ℝ) / 6 * (log ((N : ℝ) + H) - 2)|

def reserveLinkPairs {n : ℕ} (S : Finset (Finset (Fin n))) (v : Fin n) (R : Finset (Fin n)) :=
  (S.filter (fun B => v ∈ B)).filter (fun B => B.erase v ⊆ R)

def heavyLinkReserves {n : ℕ} (S : Finset (Finset (Fin n))) (v : Fin n) (H a : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard H).filter (fun R => a ≤ (reserveLinkPairs S v R).card)

def reserveMask {n : ℕ} (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) (v c : Fin n) :=
  (univ \ R).filter (fun w =>
    (∃ x ∈ R, ({v,x,w} : Finset (Fin n)) ∈ S) ∧
    (∃ y ∈ R.erase c, ({c,y,w} : Finset (Fin n)) ∈ S))

def badMask {n : ℕ} (S : Finset (Finset (Fin n))) (H : ℕ) (v c : Fin n) :=
  ((univ : Finset (Fin n)).powersetCard H).filter fun R =>
    c ∈ R ∧ v ∉ R ∧ 3000 ≤ (reserveMask S R v c).card

def GoodReserve {n : ℕ} (S : Finset (Finset (Fin n))) (R : Finset (Fin n)) : Prop :=
  (∀ v, (reserveLinkPairs S v R).card < 1000) ∧
  (∀ v ∉ R, ∀ c ∈ R, (reserveMask S R v c).card < 3000)

def activeOrdinary {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    (R : Finset (Fin n)) (c : Fin n) :=
  (univ \ R) \ (R.erase c).image (linkMate S hs c)

def maskedNeighbours {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    (R C : Finset (Fin n)) (c v : Fin n) :=
  C.image (linkMate S hs v) ∩ activeOrdinary hs R c

def insertLeaveBlock {N i : ℕ} (P : PackingLevel N i) (B : Finset (Fin N))
    (h : B ∈ leaveTriangles P) : PackingLevel N (i+1) :=
  ⟨insert B P.val,(insert_leaveTriangle_packing P h).2⟩

open scoped Classical in
def insertedTest {N i : ℕ} (F : PackingLevel N (i+1) → Fin N → ℝ)
    (x : Fin N) (P : PackingLevel N i) (a b : Fin N) : ℝ :=
  if ht : ({x,a,b} : Finset (Fin N)) ∈ leaveTriangles P then
    F (insertLeaveBlock P {x,a,b} ht) a else 0

open scoped Classical in
def simpleForwardMean {N i : ℕ} (hn : 1 ≤ N) (j : ℕ) (h : ℝ) (P : PackingLevel N i) :=
  (N : ℝ)⁻¹ * ∑ x : Fin N, if sinkhornValidRule h (ambientGraphMat hn P x) then
    simpleFwdWeightSum (j := j) hn P x h (sinkhornRule h (ambientGraphMat hn P x)) else 0

open scoped Classical in
def simpleReverseMean {N i : ℕ} (hn : 1 ≤ N) (j : ℕ) (h : ℝ) (P : PackingLevel N i) :=
  (N : ℝ)⁻¹ * ∑ x : Fin N, if sinkhornValidRule h (ambientGraphMat hn P x) then
    simpleRevWeightSum (j := j) hn P x h (sinkhornRule h (ambientGraphMat hn P x)) else 0

def sparseScale (L h : ℝ) := 1 / (h * √h) + 1 / L

open scoped Classical in
def SharpPathMeans (N i : ℕ) (hn : 1 ≤ N) (ε : ℝ) : Prop :=
  let L : ℝ := N - (1 : ℝ)
  let p := packingDensity N i
  let h := L * p
  ∃ j : ℕ, 1 ≤ j ∧
    let F := h ^ 2 / L * (1 - p) ^ j * (1 - 1 / h) ^ (j - 1)
    let R := L / h * (1 - p) ^ (j + 1) * (1 - 1 / h) ^ j
    |(N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N i =>
        if sinkhornValidRule h (ambientGraphMat hn P x) then
          simpleFwdWeightSum (j := j) hn P x h (sinkhornRule h (ambientGraphMat hn P x))
        else 0) - F| ≤ ε * F ∧
    |(N : ℝ)⁻¹ * ∑ x : Fin N, unifExp (fun P : PackingLevel N (i+1) =>
        if sinkhornValidRule h (ambientGraphMat hn P x) then
          simpleRevWeightSum (j := j) hn P x h (sinkhornRule h (ambientGraphMat hn P x))
        else 0) - R * (1 + 1 / h)| ≤ ε * (R * (1 + 1 / h))

def repairLogCharge (n H m : ℕ) : ℝ :=
  ((H * H / 6 : ℕ) : ℝ) * log 2 + log (30 * (m : ℝ) + 1) +
    30 * (m : ℝ) * (log 2 + 3 * log n)

def levelDeviation (r : ReserveSplit) : ℝ :=
  ∑ i ∈ range r.I, log (levelRatio r.N i) - r.N * denseCorrection 1

def pinDeviation (r : ReserveSplit) : ℝ :=
  ∑ k ∈ range r.N, log (pinMass r.N r.I r.H k) - r.N * pinCentre r.H

def completionDeviation (r : ReserveSplit) : ℝ :=
  log (stsCard r.n) - (log (regularCount r.N r.I r.H) + r.N * gRate r.H)

def allowed (p : BudgetParams) : Prop :=
    ((1 / 3 : ℚ) < p.α ∧ p.α ≤ 12 / 25 ∧ 0 < p.σ ∧ p.σ < p.α ∧
     0 < p.δ ∧ p.δ < 2 * p.α / 3 ∧ 0 < p.ξ ∧ p.ξ < p.α / 2 ∧
     0 < p.β ∧ p.β < 1 / 2 ∧ p.α + p.β < 1 ∧
     p.α + p.ξ < 1 ∧ 3 * p.α / 2 + p.ξ < 1)

def cycleSlack (p : BudgetParams) (g : ℚ) : Prop :=
    (p.twoGroupExp ≤ 2 * p.α - g ∧ p.midMatch1Exp ≤ 2 * p.α - g ∧
     p.midMatch2Exp ≤ 2 * p.α - g ∧ p.peelLowerExp ≤ 2 * p.α - g ∧
     p.factorChargeExp ≤ 2 * p.α - g)

def SectionEstimates (p : BudgetParams) : Prop :=
  ∃ (k n₀ : ℕ) (C : ℝ), 1 ≤ k ∧ 0 < C ∧
    ∀ n ≥ n₀, ∀ r : ReserveSplit, r.n = n →
    (r.H : ℝ) ≤ (n : ℝ) ^ (p.α : ℝ) → (n : ℝ) ^ (p.α : ℝ) < (r.H : ℝ) + 6 →
    let T := fun a : ℚ => (n : ℝ) ^ (a : ℝ)
    let W := C * (log n) ^ k
    |levelDeviation r| ≤ W * (T p.denseExp + T p.sparseHExp + T p.sparsePExp) ∧
    |pinDeviation r| ≤ W * (T p.endPinExp + T p.midPin1Exp + T p.midPin2Exp + T p.midPin3Exp) ∧
    |completionDeviation r| ≤ W * (T p.reserveExp + T p.twoGroupExp + T p.midMatch1Exp +
      T p.midMatch2Exp + T p.peelLowerExp + T p.factorChargeExp)

def EnumerationRate (t : ℝ) : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n ≥ n₀, IsAdmissible n →
    0 < stsCard n ∧
    |log (stsCard n) - ((n : ℝ) * (n - 1 : ℝ) / 6 * (log n - 2) +
      (1 / 12 + log 2 / 2) * n)| ≤ C * (n : ℝ) ^ t

/-! ## DegreeBalance -/

theorem degreeFibre_balance {N I : ℕ} (d : Fin N → ℕ) {x y : Fin N}
    (hxy : x ≠ y) (hgap : d y + 4 ≤ d x) :
    (degreeFibre (I := I) d).card ≤ (degreeFibre (I := I) (balanceList d x y)).card :=
  StsE2E.degreeFibre_balance d hxy hgap

theorem balance_energy_decreases {N : ℕ} (d : Fin N → ℕ) {x y : Fin N}
    (hxy : x ≠ y) (hgap : d y + 4 ≤ d x) :
    ∑ v, (balanceList d x y v) ^ 2 < ∑ v, d v ^ 2 :=
  StsE2E.balance_energy_decreases d hxy hgap

theorem degreeFibre_maximal {N I H : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (d : Fin N → ℕ) :
    (degreeFibre (I := I) d).card ≤ (degreeFibre (I := I) (fun _ : Fin N => H)).card :=
  StsE2E.degreeFibre_maximal hN hH he d

theorem packingCount_le_regular {N I H : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) :
    packingCount N I ≤ N ^ N * regularCount N I H :=
  StsE2E.packingCount_le_regular hN hH he

theorem reserve_regular_pos (r : ReserveSplit) (hh : 2 ≤ r.H) :
    0 < regularCount r.N r.I r.H :=
  StsE2E.reserve_regular_pos r hh

/-! ## ReserveChoice -/

theorem choose_reserve {α : ℝ} (ha : 1 / 3 < α) (hb : α < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsAdmissible n →
      ∃ r : ReserveSplit, r.n = n ∧
      (r.H : ℝ) ≤ (n : ℝ) ^ α ∧ (n : ℝ) ^ α < (r.H : ℝ) + 6 ∧
      2 ≤ r.H ∧ 2 * r.H + 2 ≤ r.N ∧ r.N ≤ r.H ^ 3 :=
  StsE2E.choose_reserve ha hb

/-! ## CyclicPacking -/

theorem cyclicPacking_partial (N : ℕ) [NeZero N] : IsPartialSTS N (cyclicPacking N) :=
  StsE2E.cyclicPacking_partial N

theorem cyclicPacking_leave (N : ℕ) [NeZero N] :
    ∑ v : Fin N, (leaveGraph N (cyclicPacking N)).degree v ≤ 2 * N :=
  StsE2E.cyclicPacking_leave N

theorem packingLevel_nonempty_of_leave {N i : ℕ} (hN : 0 < N)
    (hi : 6 * i + 2 * N ≤ N * (N - 1)) : Nonempty (PackingLevel N i) :=
  StsE2E.packingLevel_nonempty_of_leave hN hi

/-! ## NativeCounts -/

theorem stsCard_eq_packingCount {n b : ℕ} (hb : 6 * b = n * (n - 1)) :
    stsCard n = packingCount n b :=
  StsE2E.stsCard_eq_packingCount hb

theorem stsCard_eventually_pos (hBKLO : DenseTriangleDecompProp) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsAdmissible n → 0 < stsCard n :=
  StsE2E.stsCard_eventually_pos hBKLO

theorem pinnedFamily_terminal (N I H : ℕ) :
    (pinnedFamily N I H N).card = regularCount N I H :=
  StsE2E.pinnedFamily_terminal N I H

theorem pinMass_telescope {N I H : ℕ} (hR : 0 < regularCount N I H) :
    log (regularCount N I H) - log (packingCount N I) =
      ∑ k ∈ range N, log (pinMass N I H k) :=
  StsE2E.pinMass_telescope hR

/-! ## LevelLedger -/

theorem packingCount_zero (N : ℕ) : packingCount N 0 = 1 :=
  StsE2E.packingCount_zero N

theorem packingDensity_eq {N i : ℕ} (hN : 3 ≤ N) (hi : 6 * i ≤ N * (N - 1)) :
    packingDensity N i = (packingCapacity N - i) / packingCapacity N :=
  StsE2E.packingDensity_eq hN hi

theorem packingBaseline_step {N i : ℕ} (hN : 3 ≤ N) (hi : 6 * i < N * (N - 1)) :
    packingBaseline N (i + 1) - packingBaseline N i =
      log (tripleScale N * packingDensity N i ^ 3 / ((i + 1 : ℕ) : ℝ)) :=
  StsE2E.packingBaseline_step hN hi

theorem packing_log_telescope {N I : ℕ} (hN : 3 ≤ N) (hI : 6 * I ≤ N * (N - 1))
    (hne : ∀ i ≤ I, Nonempty (PackingLevel N i)) :
    log (packingCount N I) - packingBaseline N I = ∑ i ∈ range I, log (levelRatio N i) :=
  StsE2E.packing_log_telescope hN hI hne

/-! ## SparseLevelRatio -/

theorem packingLevel_nonempty_enlarged {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧ ∀ (N i : ℕ), N₀ ≤ N → 6 * i ≤ N * (N - 1) →
      (1 / 2 : ℝ) * (N : ℝ) ^ κ₀ ≤ ((N - 1 : ℕ) : ℝ) * packingDensity N i →
      Nonempty (PackingLevel N i) :=
  StsE2E.packingLevel_nonempty_enlarged hκ₀

theorem four_term_cancellation {q r x d t ε : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    (ht : 0 ≤ t) (ht' : t ≤ d) (hr : |r - 1| ≤ 4 * ε)
    (hbal : q * ((1 - d) * ((1 - x) * (1 + x))) = r * (1 + t)) :
    |q - 1| ≤ 16 * ε + 6 * d + 3 * x ^ 2 :=
  StsE2E.four_term_cancellation hx hx' hd hd' ht ht' hr hbal

/-! ## SparseTail -/

theorem abs_log_level_le {q δ : ℝ} (he : |q - 1| ≤ δ) (hd : δ ≤ 1 / 2) :
    |log q| ≤ 2 * δ :=
  StsE2E.abs_log_level_le he hd

theorem inv_sqrt_mesh {x y N : ℝ} (hy : 0 < y) (hn : 0 < N) (hd : x - y = 6 / N) :
    1 / (x * √x) ≤ N / 3 * (1 / √y - 1 / √x) :=
  StsE2E.inv_sqrt_mesh hy hn hd

theorem sparse_tail_sum {N L C : ℝ} {K : ℕ} (h q : ℕ → ℝ)
    (hn : 0 < N) (_hl : 0 < L) (hc : 0 ≤ C)
    (hh : ∀ k ≤ K, 0 < h k)
    (step : ∀ k < K, h k - h (k+1) = 6 / N)
    (hsharp : ∀ k < K, |q k - 1| ≤ C * (1 / (h k * √(h k)) + 1 / L))
    (hsmall : ∀ k < K, C * (1 / (h k * √(h k)) + 1 / L) ≤ 1 / 2) :
    ∑ k ∈ range K, |log (q k)| ≤ 2 * C * (N / (3 * √(h K)) + K / L) :=
  StsE2E.sparse_tail_sum h q hn _hl hc hh step hsharp hsmall

theorem packing_log_split_bound {N J K : ℕ} (hn : 3 ≤ N)
    (hi : 6 * (J+K) + 2 * N ≤ N * (N - 1))
    {C A D : ℝ} (hc : 0 ≤ C)
    (hdense : |(∑ i ∈ range J, log (levelRatio N i)) - A| ≤ D)
    (hsharp : ∀ k < K, let h := ((N : ℝ) - 1) * packingDensity N (J+k)
                       |levelRatio N (J+k) - 1| ≤ C * (1 / (h * √h) + 1 / ((N : ℝ) - 1)))
    (hsmall : ∀ k < K, let h := ((N : ℝ) - 1) * packingDensity N (J+k)
                       C * (1 / (h * √h) + 1 / ((N : ℝ) - 1)) ≤ 1 / 2) :
    let H := ((N : ℝ) - 1) * packingDensity N (J+K)
    |log (packingCount N (J+K)) - packingBaseline N (J+K) - A| ≤
      D + 2 * C * ((N : ℝ) / (3 * √H) + K / ((N : ℝ) - 1)) :=
  StsE2E.packing_log_split_bound hn hi hc hdense hsharp hsmall

/-! ## RepairCount -/

theorem repair_count_le (hBKLO : DenseTriangleDecompProp) :
    ∃ H₀ : ℕ, 200000 ≤ H₀ ∧
      ∀ {n H m : ℕ}, IsAdmissible n → H₀ ≤ H →
        ∀ R : Finset (Fin n), R.card = H → 25000 * m ≤ H * H →
        ∀ A : Finset (Finset (Finset (Fin n))),
        (∀ P ∈ A, IsPartialSTS n P ∧ totalResDeficit R P = 0 ∧
          totalOrdDeg R P ≤ 2 * m ∧
          (∀ v : Fin n, v ∉ R → 100 * (leaveNb P v).card ≤ H) ∧
          ∃ T ⊆ R, T.card = H / 5 ∧ ∀ x ∈ T, crossDeg R P x = 0) →
        A.card ≤ stsCard n * (2 ^ (H * H / 6) * (30 * m + 1) * (2 * n ^ 3) ^ (30 * m)) :=
  StsE2E.repair_count_le hBKLO

theorem log_repair_cost {n H m a : ℕ} (hn : 1 ≤ n) (ha : 0 < a)
    (hc : a ≤ stsCard n * (2 ^ (H * H / 6) * (30 * m + 1) * (2 * n ^ 3) ^ (30 * m))) :
    0 < stsCard n ∧
    Real.log a ≤ Real.log (stsCard n) + ((H * H / 6 : ℕ) : ℝ) * Real.log 2 +
      Real.log (30 * (m : ℝ) + 1) + 30 * (m : ℝ) * (Real.log 2 + 3 * Real.log n) :=
  StsE2E.log_repair_cost hn ha hc

/-! ## StirlingLedger -/

theorem log_stirling_remainder (n : ℕ) (hn : 0 < n) :
    |log (stirlingSeq n) - log (√π)| ≤ 1 / (12 * n) :=
  StsE2E.log_stirling_remainder n hn

theorem matching_pin_cancellation (H : ℕ) (hH : 0 < H) :
    |gRate H + pinCentre H - ((H : ℝ) / 2 * (log H - 2) + log 2)| ≤
      1 / (12 * H) :=
  StsE2E.matching_pin_cancellation H hH

theorem gamma_difference_bound (x : ℝ) (hx : 0 < x) (m : ℕ) :
    |log (Gamma (x + m + 1)) - log (Gamma (x + 1)) -
      (logPrimitive (x + m) - logPrimitive x)| ≤ log (x + m) - log x :=
  StsE2E.gamma_difference_bound x hx m

theorem shiftedBaseline_error {N H I : ℕ} (hn : 3 ≤ N) (hh : 0 < H) (hi : 0 < I)
    (he : (I : ℝ) = N * ((N : ℝ) - 1 - H) / 6) :
    |packingBaseline N I + N * (gRate H + pinCentre H) - shiftedBaseline N H I| ≤
      2 + log I / 2 + 3 * (log ((N : ℝ) - 1) - log H) + N * (1 / (12 * (H : ℝ))) :=
  StsE2E.shiftedBaseline_error hn hh hi he

theorem host_shift_bound {N H I : ℝ} (hh : 1 ≤ H) (hn : 2 * H + 2 ≤ N)
    (hi : I = N * (N - 1 - H) / 6) :
    |shiftedBaseline N H I + N * denseCorrection 1 -
      ((N + H) * (N + H - 1) / 6 * (log (N + H) - 2) +
        (1 / 12 + log 2 / 2) * (N + H) -
        H * (H - 1) / 6 * (log (N + H) - 2))| ≤ 7 * H ^ 2 :=
  StsE2E.host_shift_bound hh hn hi

theorem reserve_ledger (r : ReserveSplit) (hn : 2 * r.H + 2 ≤ r.N) :
    |packingBaseline r.N r.I + r.N * (gRate r.H + pinCentre r.H + denseCorrection 1) -
      enumerationCentre r.n| ≤ ledgerError r.N r.H r.I :=
  StsE2E.reserve_ledger r hn

/-! ## Enumeration -/

theorem ledgerError_le (r : ReserveSplit) (hn : 2 * r.H + 2 ≤ r.N) (hu : r.N ≤ r.H ^ 3) :
    ledgerError r.N r.H r.I ≤ 16 * (r.H : ℝ) ^ 2 * (1 + log r.n) :=
  StsE2E.ledgerError_le r hn hu

theorem enumeration_decomposition (r : ReserveSplit) (hh : 2 ≤ r.H)
    (hn : 2 * r.H + 2 ≤ r.N) (hu : r.N ≤ r.H ^ 3) :
    |log (stsCard r.n) - enumerationCentre r.n -
      (levelDeviation r + pinDeviation r + completionDeviation r)| ≤
        16 * (r.H : ℝ) ^ 2 * (1 + log r.n) :=
  StsE2E.enumeration_decomposition r hh hn hu

theorem enumeration_bound (r : ReserveSplit) (hh : 2 ≤ r.H)
    (hn : 2 * r.H + 2 ≤ r.N) (hu : r.N ≤ r.H ^ 3) :
    |log (stsCard r.n) - enumerationCentre r.n| ≤
      16 * (r.H : ℝ) ^ 2 * (1 + log r.n) +
        (|levelDeviation r| + |pinDeviation r| + |completionDeviation r|) :=
  StsE2E.enumeration_bound r hh hn hu

/-! ## ReserveDeficit -/

open scoped Classical in
theorem link_union_card {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsPartialSTS n S)
    (v : Fin n) {A : Finset (Finset (Fin n))} (ha : A ⊆ S.filter (fun B => v ∈ B)) :
    (A.biUnion (fun B => B.erase v)).card = 2 * A.card :=
  StsE2E.link_union_card hs v ha

open scoped Classical in
theorem reserve_link_exception_count {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsPartialSTS n S) (hn : 0 < n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    n^39 * (univ.biUnion fun v : Fin n => heavyLinkReserves S v H 1000).card ≤ n.choose H :=
  StsE2E.reserve_link_exception_count hs hn hh hsize

open scoped Classical in
theorem exists_reserve_small_links {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsPartialSTS n S) (hn : 2 ≤ n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    ∃ R : Finset (Fin n), R.card = H ∧ ∀ v, (reserveLinkPairs S v R).card < 1000 :=
  StsE2E.exists_reserve_small_links hs hn hh hsize

open scoped Classical in
theorem badMask_count {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsSTS n S) (hn : 0 < n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) (v c : Fin n) :
    n^40 * (badMask S H v c).card ≤ 3 * n.choose H :=
  StsE2E.badMask_count hs hn hh hsize v c

open scoped Classical in
theorem reserve_deficit_count {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsSTS n S) (hn : 0 < n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    n^38 * (((univ : Finset (Fin n)).powersetCard H).filter
      (fun R => ¬GoodReserve S R)).card ≤ 4 * n.choose H :=
  StsE2E.reserve_deficit_count hs hn hh hsize

open scoped Classical in
theorem many_good_reserves {n H : ℕ} {S : Finset (Finset (Fin n))}
    (hs : IsSTS n S) (hn : 2 ≤ n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    n.choose H ≤ 2 * (((univ : Finset (Fin n)).powersetCard H).filter (GoodReserve S)).card :=
  StsE2E.many_good_reserves hs hn hh hsize

open scoped Classical in
theorem exists_popular_reserve {n H : ℕ} (hn : 2 ≤ n) (hh : H ≤ n)
    (hsize : (H : ℝ) ≤ (n : ℝ)^(12/25 : ℝ)) :
    ∃ R : Finset (Fin n), R.card = H ∧
      stsCard n ≤ 2 * ((univ : Finset {S // IsSTS n S}).filter
        (fun S => GoodReserve S.val R)).card :=
  StsE2E.exists_popular_reserve hn hh hsize

open scoped Classical in
theorem masked_degree_bounds {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    {R C : Finset (Fin n)} (hC : C ⊆ R) {c v : Fin n} (hv : v ∉ R) :
    (maskedNeighbours hs R C c v).card ≤ C.card ∧
    C.card - (maskedNeighbours hs R C c v).card ≤
      2 * (reserveLinkPairs S v R).card + (reserveMask S R v c).card :=
  StsE2E.masked_degree_bounds hs hC hv

open scoped Classical in
theorem masked_degree_deficit {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    {R C : Finset (Fin n)} (hg : GoodReserve S R) (hC : C ⊆ R) {c v : Fin n}
    (hc : c ∈ R) (hv : v ∈ activeOrdinary hs R c) :
    (maskedNeighbours hs R C c v).card ≤ C.card ∧
    C.card - (maskedNeighbours hs R C c v).card ≤ 5000 :=
  StsE2E.masked_degree_deficit hs hg hC hc hv

open scoped Classical in
theorem total_masked_deficit {n : ℕ} {S : Finset (Finset (Fin n))} (hs : IsSTS n S)
    {R C : Finset (Fin n)} (hC : C ⊆ R) {c : Fin n} (hc : c ∈ R) :
    ∑ v ∈ activeOrdinary hs R c, (C.card - (maskedNeighbours hs R C c v).card) ≤
      2 * C.card * (R.card - 1) :=
  StsE2E.total_masked_deficit hs hC hc

/-! ## WeightedDeletion -/

theorem weighted_block_insertion {N i : ℕ} (B : Finset (Fin N))
    (F : PackingLevel N (i+1) → ℝ) :
    (∑ P : PackingLevel N i,
      if h : B ∈ leaveTriangles P then F (insertLeaveBlock P B h) else 0) =
      ∑ Q : PackingLevel N (i+1), if B ∈ Q.val then F Q else 0 :=
  StsE2E.weighted_block_insertion B F

theorem linkMatEntry_block {N i : ℕ} (P : PackingLevel N i) (x y z : Fin N) :
    linkMatEntry P x y z = if ({x,y,z} : Finset (Fin N)) ∈ P.val then 1 else 0 :=
  StsE2E.linkMatEntry_block P x y z

theorem exact_weighted_deletion {N i : ℕ} [Nonempty (PackingLevel N i)]
    [Nonempty (PackingLevel N (i+1))] (x : Fin N) (F : PackingLevel N (i+1) → Fin N → ℝ) :
    unifExp (fun Q : PackingLevel N (i+1) =>
      ∑ a ∈ univ.erase x, (1 - leaveAdj Q x a) * F Q a) =
    (Fintype.card (PackingLevel N i) : ℝ) / Fintype.card (PackingLevel N (i+1)) *
      unifExp (fun P : PackingLevel N i => ∑ a, ∑ b, insertedTest F x P a b) :=
  StsE2E.exact_weighted_deletion x F

theorem ambient_insert_invariant {N i : ℕ} (hn : 1 ≤ N) (P : PackingLevel N i)
    {B : Finset (Fin N)} (ht : B ∈ leaveTriangles P) {x : Fin N} (hx : x ∈ B) :
    ambientGraphMat hn (insertLeaveBlock P B ht) x = ambientGraphMat hn P x :=
  StsE2E.ambient_insert_invariant hn P ht hx

theorem insertedTest_eq_zero_off_triangle {N i : ℕ} (F : PackingLevel N (i+1) → Fin N → ℝ)
    (x : Fin N) (P : PackingLevel N i) (a b : Fin N) :
    (leaveAdj P a b + linkMatEntry P x a b) * leaveAdj P x a * leaveAdj P x b *
        insertedTest F x P a b = insertedTest F x P a b :=
  StsE2E.insertedTest_eq_zero_off_triangle F x P a b

/-! ## SparseCoarseRatioMain -/

open scoped Classical in
theorem simpleForwardMean_bound {N i j : ℕ} (hn : 2 ≤ N) (hj : 1 ≤ j)
    {h : ℝ} (hh : 0 < h) (P : PackingLevel N i) :
    |simpleForwardMean (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hn) j h P| ≤ (N : ℝ) :=
  StsE2E.simpleForwardMean_bound hn hj hh P

open scoped Classical in
theorem simpleReverseMean_bound {N i j : ℕ} (hn : 2 ≤ N)
    {h : ℝ} (hh : 0 < h) (P : PackingLevel N i) :
    |simpleReverseMean (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hn) j h P| ≤ 4 * N / h :=
  StsE2E.simpleReverseMean_bound hn hh P

open scoped Classical in
theorem restore_typical_mean {N i : ℕ} [Nonempty (PackingLevel N i)]
    (g : PackingLevel N i → ℝ) {μ ε h s : ℝ} (hn : 20 ≤ N)
    (hg : ∀ P, |g P| ≤ 4 * N)
    (ht : unifProb (fun P : PackingLevel N i => ¬TypicalEvent h s P) ≤ 14 * (N : ℝ)^(-30 : ℤ))
    (hμ : 1 / (N : ℝ)^2 ≤ μ)
    (hmean : |unifExp (fun P => if TypicalEvent h s P then g P else 0) - μ| ≤ ε * μ) :
    |unifExp g - μ| ≤ (ε + 1 / (N : ℝ)^2) * μ :=
  StsE2E.restore_typical_mean g hn hg ht hμ hmean

open scoped Classical in
theorem adjacent_typical_tails {κ : ℝ} (hk : 0 < κ) :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, ∀ i : ℕ, 6*(i+1) + 2*N ≤ N*(N-1) →
      let h := ((N : ℝ)-1) * packingDensity N i
      (1/2 : ℝ) * (N : ℝ)^κ ≤ h → h ≤ ((N : ℝ)-1)/8 →
      unifProb (fun P : PackingLevel N i => ¬TypicalEvent h 1 P) ≤ 14 * (N : ℝ)^(-30 : ℤ) ∧
      unifProb (fun P : PackingLevel N (i+1) => ¬TypicalEvent h 2 P) ≤ 14 * (N : ℝ)^(-30 : ℤ) :=
  StsE2E.adjacent_typical_tails hk

open scoped Classical in
theorem coarse_ratio_of_typical_means {N i j : ℕ} (hn : 20 ≤ N) (hj : 1 ≤ j)
    (hi : 6*(i+1) + 2*N ≤ N*(N-1)) {C : ℝ} (hc : 1 ≤ C) :
    let L := (N : ℝ)-1
    let p := packingDensity N i
    let h := L * p
    let F := h^2 / L * (1-p)^j * (1-1/h)^(j-1)
    let R := L / h * (1-p)^(j+1) * (1-1/h)^j
    6*C ≤ h → h ≤ L/8 → 1 / (N : ℝ)^2 ≤ F → 1 / (N : ℝ)^2 ≤ R →
    unifProb (fun P : PackingLevel N i => ¬TypicalEvent h 1 P) ≤ 14 * (N : ℝ)^(-30 : ℤ) →
    unifProb (fun P : PackingLevel N (i+1) => ¬TypicalEvent h 2 P) ≤ 14 * (N : ℝ)^(-30 : ℤ) →
    |unifExp (fun P : PackingLevel N i => if TypicalEvent h 1 P then
      simpleForwardMean (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 19)) hn) j h P else 0) - F| ≤ C/h * F →
    |unifExp (fun P : PackingLevel N (i+1) => if TypicalEvent h 2 P then
      simpleReverseMean (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 19)) hn) j h P else 0) - R| ≤ C/h * R →
    |levelRatio N i - 1| ≤ 57*C/h :=
  StsE2E.coarse_ratio_of_typical_means hn hj hi hc

/-! ## SignedLinks -/

theorem root_link_sum {N i : ℕ} (P : PackingLevel N i) (y z : Fin N) :
    ∑ x, linkMatEntry P x y z = 1 - (if z = y then 1 else 0) - leaveAdj P y z :=
  StsE2E.root_link_sum P y z

theorem signed_link_identity {N i : ℕ} (P : PackingLevel N i) (d : Fin N → ℝ) :
    ∑ x, ∑ y, ∑ z, linkMatEntry P x y z * d y * d z =
      (∑ y, d y)^2 - ∑ y, d y ^ 2 - ∑ y, ∑ z, leaveAdj P y z * d y * d z :=
  StsE2E.signed_link_identity P d

theorem leave_shift_sum {N i : ℕ} (P : PackingLevel N i) (h : ℝ) :
    ∑ y : Fin N, (((leaveGraph N P.val).degree y : ℝ) - h) =
      ((N * (N-1) - 6*i : ℕ) : ℝ) - N * h :=
  StsE2E.leave_shift_sum P h

theorem adjacent_variance_shift {N i : ℕ} (P : PackingLevel N (i+1))
    (hn : 0 < N) (hi : 6 * (i+1) ≤ N * (N-1)) :
    let h := ((N * (N-1) - 6*i : ℕ) : ℝ) / N
    let d := fun y => ((leaveGraph N P.val).degree y : ℝ)
    (∑ y, (d y - h)^2) / N =
      (∑ y, (d y - (h - 6 / N))^2) / N + 36 / (N : ℝ)^2 :=
  StsE2E.adjacent_variance_shift P hn hi

theorem refined_triangle_of_coarse {N i : ℕ} (hn : 3 ≤ N)
    [Nonempty (PackingLevel N i)]
    (hp : 0 < packingDensity N i) {C : ℝ}
    (hcoarse : |levelRatio N i - 1| ≤ C / (((N : ℝ) - 1) * packingDensity N i)) :
    let L := (N : ℝ) - 1
    let p := packingDensity N i
    let h := L * p
    |unifExp (traceA3 (N := N) (i := i)) / (N * h) - (L - 1) * h^2 / L^2| ≤ C * p :=
  StsE2E.refined_triangle_of_coarse hn hp hcoarse

/-! ## PinTail -/

theorem pin_tail_card {N I H : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (k : ℕ) :
    (pinnedFamily N I H k).card ≤ N ^ (N-k) * regularCount N I H :=
  StsE2E.pin_tail_card hN hH he k

theorem pin_tail_log {N I H : ℕ} (hn : 0 < N) (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (hr : 0 < regularCount N I H)
    (k m : ℕ) (hk : k + m = N) :
    |∑ j ∈ range m, log (pinMass N I H (k+j))| ≤ (m : ℝ) * log N :=
  StsE2E.pin_tail_log hn hN hH he hr k m hk

/-! ## PinEndpoints -/

theorem pin_next_card {N I H k : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (hk : k < N) :
    (pinnedFamily N I H k).card ≤ N^4 * (pinnedFamily N I H (k+1)).card :=
  StsE2E.pin_next_card hN hH he hk

theorem pin_log_cost {N I H k : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (hk : k < N)
    (hr : 0 < regularCount N I H) :
    |log (pinMass N I H k)| ≤ 4 * log N :=
  StsE2E.pin_log_cost hN hH he hk hr

/-! ## SharpPathRatio -/

theorem sparseScale_eq {L p : ℝ} (hl : 0 < L) (hp : 0 < p) :
    sparseScale L (L*p) = (1 / √(L*p) + p) / (L*p) :=
  StsE2E.sparseScale_eq hl hp

theorem sparseScale_le {L h : ℝ} (hh : 2 ≤ h) (hL : h ≤ L) :
    sparseScale L h ≤ 2 / h :=
  StsE2E.sparseScale_le hh hL

theorem sharp_ratio_at_level {N i : ℕ} (hn : 20 ≤ N) (hi : 6*i ≤ N*(N-1))
    (hh : 2 ≤ ((N : ℝ) - 1) * packingDensity N i) (hp : packingDensity N i ≤ 1/10)
    {W : ℝ} (hw : 1 ≤ W) :
    let L := (N : ℝ) - 1
    let h := L * packingDensity N i
    W * sparseScale L h ≤ 1/2 →
    SharpPathMeans N i (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 19)) hn) (W * sparseScale L h) →
    Nonempty (PackingLevel N (i+1)) ∧ |levelRatio N i - 1| ≤ 22 * W * sparseScale L h :=
  StsE2E.sharp_ratio_at_level hn hi hh hp hw

theorem sparse_ratio_of_sharp_paths {κ C : ℝ} {k : ℕ} {n₀ : ℕ}
    (hκ : 0 < κ) (hc : 1 ≤ C)
    (means : ∀ N ≥ n₀, ∀ i : ℕ, ∀ hn : 20 ≤ N, 6*i ≤ N*(N-1) →
      let L := (N : ℝ) - 1
      let h := L * packingDensity N i
      (N : ℝ)^κ ≤ h → h ≤ L/10 →
      SharpPathMeans N i (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 19)) hn) (C * log N ^ k * sparseScale L h)) :
    ∃ n₁ : ℕ, ∀ N ≥ n₁, ∀ i : ℕ, 6*i ≤ N*(N-1) →
      let L := (N : ℝ) - 1
      let p := packingDensity N i
      let h := L * p
      (N : ℝ)^κ ≤ h → h ≤ L/10 →
      Nonempty (PackingLevel N i) ∧ Nonempty (PackingLevel N (i+1)) ∧
      |levelRatio N i - 1| ≤ 22 * C * log N ^ k * ((1 / √h + p) / h) ∧
      22 * C * log N ^ k * sparseScale L h ≤ 1/2 :=
  StsE2E.sparse_ratio_of_sharp_paths hκ hc means

/-! ## FiniteAssembly -/

theorem reserve_host_eq (r : ReserveSplit) :
    r.N * r.H + 6 * r.I = r.N * (r.N - 1) :=
  StsE2E.reserve_host_eq r

theorem reserve_mesh_end (r : ReserveSplit) (hn : 3 ≤ r.N) :
    ((r.N : ℝ) - 1) * packingDensity r.N r.I = (r.H : ℝ) :=
  StsE2E.reserve_mesh_end r hn

theorem reserve_level_bound (r : ReserveSplit) (hn : 20 ≤ r.N) (hh : 2 ≤ r.H)
    {J K : ℕ} (hj : J+K = r.I) {D W : ℝ} (hw : 1 ≤ W)
    (hd : |(∑ i ∈ range J, log (levelRatio r.N i)) - r.N * denseCorrection 1| ≤ D)
    (hs : ∀ k < K,
      let L := (r.N : ℝ) - 1
      let p := packingDensity r.N (J+k)
      let h := L * p
      p ≤ 1/10 ∧ 22 * W * sparseScale L h ≤ 1/2 ∧
      SharpPathMeans r.N (J+k) (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 19)) hn) (W * sparseScale L h)) :
    |levelDeviation r| ≤ D + 44 * W * ((r.N : ℝ) / (3 * √r.H) + K / ((r.N : ℝ) - 1)) :=
  StsE2E.reserve_level_bound r hn hh hj hw hd hs

theorem reserve_pin_bound (r : ReserveSplit) (hh : 2 ≤ r.H) {m b : ℕ}
    (hb : m + b + m = r.N) {D : ℝ}
    (hmid : |∑ j ∈ range b, (log (pinMass r.N r.I r.H (m+j)) - pinCentre r.H)| ≤ D) :
    |pinDeviation r| ≤ D + m * (5 * log r.N + 2 * |pinCentre r.H|) :=
  StsE2E.reserve_pin_bound r hh hb hmid

theorem completion_of_repair_family (hBKLO : DenseTriangleDecompProp) :
    ∃ H₀ : ℕ, 200000 ≤ H₀ ∧
      ∀ r : ReserveSplit, H₀ ≤ r.H →
      ∀ (m : ℕ) (R : Finset (Fin r.n)), R.card = r.H → 25000 * m ≤ r.H * r.H →
      ∀ A : Finset (Finset (Finset (Fin r.n))), 0 < A.card →
      (∀ P ∈ A, IsPartialSTS r.n P ∧ totalResDeficit R P = 0 ∧
        totalOrdDeg R P ≤ 2 * m ∧
        (∀ v : Fin r.n, v ∉ R → 100 * (leaveNb P v).card ≤ r.H) ∧
        ∃ T ⊆ R, T.card = r.H / 5 ∧ ∀ x ∈ T, crossDeg R P x = 0) →
      ∀ U V : ℝ,
      log (stsCard r.n) ≤ log (regularCount r.N r.I r.H) + r.N * gRate r.H + U →
      log (regularCount r.N r.I r.H) + r.N * gRate r.H - V ≤ log A.card →
      0 < stsCard r.n ∧ |completionDeviation r| ≤ max U (V + repairLogCharge r.n r.H m) :=
  StsE2E.completion_of_repair_family hBKLO

theorem finite_enumeration_of_local_bounds (r : ReserveSplit)
    (hn : 20 ≤ r.N) (hh : 2 ≤ r.H) (hsplit : 2*r.H + 2 ≤ r.N) (hu : r.N ≤ r.H^3)
    {J K m b : ℕ} (hj : J+K = r.I) (hb : m+b+m = r.N)
    {D W M E : ℝ} (hw : 1 ≤ W)
    (hd : |(∑ i ∈ range J, log (levelRatio r.N i)) - r.N * denseCorrection 1| ≤ D)
    (hs : ∀ k < K,
      let L := (r.N : ℝ) - 1
      let p := packingDensity r.N (J+k)
      let h := L * p
      p ≤ 1/10 ∧ 22 * W * sparseScale L h ≤ 1/2 ∧
      SharpPathMeans r.N (J+k) (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 19)) hn) (W * sparseScale L h))
    (hmid : |∑ j ∈ range b, (log (pinMass r.N r.I r.H (m+j)) - pinCentre r.H)| ≤ M)
    (hc : |completionDeviation r| ≤ E) :
    |log (stsCard r.n) - enumerationCentre r.n| ≤
      16 * (r.H : ℝ)^2 * (1 + log r.n) +
      ((D + 44 * W * ((r.N : ℝ) / (3 * √r.H) + K / ((r.N : ℝ) - 1))) +
        (M + m * (5 * log r.N + 2 * |pinCentre r.H|)) + E) :=
  StsE2E.finite_enumeration_of_local_bounds r hn hh hsplit hu hj hb hw hd hs hmid hc

/-! ## AsymptoticReduction -/

theorem exact_linear_of_section_estimates (hBKLO : DenseTriangleDecompProp)
    (inputs : ∀ p : BudgetParams, allowed p → ∀ g : ℚ, 0 < g → cycleSlack p g → SectionEstimates p)
    (ε : ℝ) (hε : 0 < ε) : EnumerationRate (6 / 7 + ε) :=
  StsE2E.exact_linear_of_section_estimates hBKLO inputs ε hε

theorem explicit_43_50_of_section_estimates (hBKLO : DenseTriangleDecompProp)
    (inputs : SectionEstimates concrete4350Params) : EnumerationRate (43 / 50) :=
  StsE2E.explicit_43_50_of_section_estimates hBKLO inputs

end
end StsE2E.Palomar
