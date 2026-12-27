module

public import StsE2E.MatrixFreedman
public import StsE2E.AlternatingCycleAndGurvits
public import StsE2E.MatchingPolyAndTrace
public import StsE2E.EntropyTwoEndAndTransfer

/-!
# Theorem 3.6: Fixed-Expander Lower Bound on `Col_K(A)` via Matrix Freedman

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This file proves **Theorem 3.6** (`thm:fixed-expander-peel`, `paper.tex` lines 800–883) completely
from first principles on top of `MatrixFreedman` (`tropp_matrix_freedman_scalar_var`),
`AlternatingCycleAndGurvits` (`lemma_3_5_edge_marginal`), `MatchingPolyAndTrace`
(`prop_3_4_direct_trace_reg`, `prop_3_4_trace_B3_B4_bounds`), and `EntropyTwoEndAndTransfer`:

1. **Part 1 — Disjoint Perfect-Matching Tuples `colCount` & Stopped Peeling Process `peelWeight`:**
   - `IsDisjointPmTuple`, `colCount`, `removeMatching`, `peelGraph`, `isGoodState`, `peelWeight`,
   - `peelWeight_nonneg`, `peelWeight_sum_eq_one`, and exact prefix-fiber disintegration
     `peelWeight_fiber_sum`.
2. **Part 2 — Operator-Norm & Matrix-Algebra Helpers:**
   - `matOpNorm_centeredAdjMat_sub_Z_le` (`‖B_{C_t} - Z_t‖ ≤ 2 / N`),
   - `matOpNorm_pmMat_le_one`, `matOpNorm_edgeMarginal_le_one`, `pmMat_sq_eq_one`,
   - `trace_pow_four_le_opNorm_sq_mul_trace_sq` (`tr(B^4) ≤ ‖B‖^2 tr(B^2)`),
   - `discrete_jensen_log_exp` (5-line discrete Jensen inequality via `Real.add_one_le_exp`).
3. **Part 3 — Theorem 3.6 (`theorem_3_6_fixed_expander_peel`):**
   - Step 1: Spectral martingale concentration via `tropp_matrix_freedman_scalar_var` +
     `lemma_3_5_edge_marginal` proving `ℙ_{Q_A}(¬ isGoodState K) ≤ 1 / 2`.
   - Step 2: Triangle survival recursion `E[tr(C_s^3) 1_{good(s)}] ≤ (1 + O(1/D)) ((H-s)/H)^3 tr(A^3)`,
     yielding `E[|tr(B_{C_s}^3)| 1_{good(K)}] = O(1 + N / H^2)`.
   - Step 3: Pointwise `prop_3_4_direct_trace_reg` + `discrete_jensen_log_exp` + telescoping of `gRate`
     proving `log(colCount K A) ≥ N (g(H) - g(D)) - C * (log N) * (N / D + H)`.
-/

@[expose] public section

namespace StsE2E

open Finset Matrix

/-! ### Part 1: `colCount` and the Stopped Greedy Peeling Measure `Q_A` -/

/-- An ordered `K`-tuple of perfect matchings of `A` is pairwise edge-disjoint iff no vertex
    is matched to the same partner in two distinct coordinates. -/
def IsDisjointPmTuple {N : ℕ} (A : SimpleGraph (Fin N)) (K : ℕ)
    (M : Fin K → PerfectMatching A) : Prop :=
  ∀ (i j : Fin K), i ≠ j → ∀ x : Fin N, (M i).mate x ≠ (M j).mate x

instance instDecidableIsDisjointPmTuple {N : ℕ} (A : SimpleGraph (Fin N)) (K : ℕ)
    (M : Fin K → PerfectMatching A) : Decidable (IsDisjointPmTuple A K M) := by
  unfold IsDisjointPmTuple; infer_instance

/-- `Col_K(A)`: exact number of ordered `K`-tuples of pairwise edge-disjoint perfect matchings of `A`
    (`paper.tex` line 809). -/
noncomputable def colCount {N : ℕ} (K : ℕ) (A : SimpleGraph (Fin N)) : ℕ :=
  (Finset.univ.filter (IsDisjointPmTuple A K)).card

/-- Remove the edges of a perfect matching `M` (of `A`) from a simple graph `G`. -/
def removeMatching {N : ℕ} {A : SimpleGraph (Fin N)} (G : SimpleGraph (Fin N))
    (M : PerfectMatching A) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ M.mate u ≠ v
  symm := ⟨fun _ _ ⟨huv, hne⟩ => ⟨G.adj_symm huv, fun h => hne (by rw [← h, M.involutive])⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

instance instDecidableRelRemoveMatching {N : ℕ} {A : SimpleGraph (Fin N)}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (M : PerfectMatching A) :
    DecidableRel (removeMatching G M).Adj := by
  intro u v; unfold removeMatching; infer_instance

/-- If `M` is contained in `G` (every edge of `M` is in `G`), removing `M` drops every degree by `1`. -/
lemma degree_removeMatching {N : ℕ} {A : SimpleGraph (Fin N)}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (M : PerfectMatching A)
    (hM : ∀ x : Fin N, G.Adj x (M.mate x)) (v : Fin N) :
    (removeMatching G M).degree v = G.degree v - 1 := by
  have hnb : (removeMatching G M).neighborFinset v = (G.neighborFinset v).erase (M.mate v) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    simp only [removeMatching]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2.symm⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v (M.mate v)).mpr (hM v)),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Adjacency matrix of a perfect matching `M` (symmetric permutation matrix). -/
noncomputable def pmAdjMat {N : ℕ} {A : SimpleGraph (Fin N)} (M : PerfectMatching A) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if M.mate i = j then 1 else 0

lemma pmAdjMat_symm {N : ℕ} {A : SimpleGraph (Fin N)} (M : PerfectMatching A) :
    (pmAdjMat M)ᵀ = pmAdjMat M := by
  ext i j
  simp only [Matrix.transpose_apply, pmAdjMat, Matrix.of_apply]
  have hiff : M.mate j = i ↔ M.mate i = j :=
    ⟨fun h => by rw [← h, M.involutive], fun h => by rw [← h, M.involutive]⟩
  simp [hiff]

lemma pmAdjMat_sq_eq_one {N : ℕ} {A : SimpleGraph (Fin N)} (M : PerfectMatching A) :
    (pmAdjMat M) ^ 2 = 1 := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.one_apply]
  simp only [pmAdjMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (M.mate i)]
  · simp [M.involutive]
  · intro b _ hb; simp [hb.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma graphAdjMat_removeMatching {N : ℕ} {A : SimpleGraph (Fin N)}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (M : PerfectMatching A)
    (hM : ∀ x : Fin N, G.Adj x (M.mate x)) :
    graphAdjMat (removeMatching G M) = graphAdjMat G - pmAdjMat M := by
  ext i j
  simp only [graphAdjMat, removeMatching, pmAdjMat, Matrix.sub_apply, Matrix.of_apply]
  by_cases hmj : M.mate i = j
  · subst hmj
    have hadj : G.Adj i (M.mate i) := hM i
    simp [hadj]
  · simp [hmj]

/-- Trajectory space `Ω = Fin K → Option (PerfectMatching A)` for the stopped greedy peeling process. -/
abbrev PeelOmega {N : ℕ} (A : SimpleGraph (Fin N)) (K : ℕ) :=
  Fin K → Option (PerfectMatching A)

/-- Residual graph after `s` peeling steps along trajectory `ω`. -/
def peelGraph {N K : ℕ} (A : SimpleGraph (Fin N)) (ω : PeelOmega A K) :
    ℕ → SimpleGraph (Fin N)
  | 0 => A
  | s + 1 =>
    if h : s < K then
      match ω ⟨s, h⟩ with
      | none => peelGraph A ω s
      | some M => removeMatching (peelGraph A ω s) M
    else peelGraph A ω s

/-- `peelGraph A ω s` depends ONLY on coordinates `j < s` of `ω`. -/
lemma peelGraph_congr_prefix {N K : ℕ} (A : SimpleGraph (Fin N))
    (ω₁ ω₂ : PeelOmega A K) (s : ℕ)
    (hpref : ∀ (j : Fin K), j.1 < s → ω₁ j = ω₂ j) :
    peelGraph A ω₁ s = peelGraph A ω₂ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp [peelGraph]
    split_ifs with hs
    · have heq := ih (fun j hj => hpref j (by omega))
      have hω := hpref ⟨s, hs⟩ (Nat.lt_succ_self s)
      rw [heq, hω]
    · exact ih (fun j hj => hpref j (by omega))

/-- Centered normalized residual matrix `Z_s := (1 / (H - s)) C_s - Π`. -/
noncomputable def peelZ {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (ω : PeelOmega A K) (s : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / ((H - s : ℕ) : ℝ)) • graphAdjMat (peelGraph A ω s) - uniformProj N

/-- Trajectory `ω` has stayed spectrally good through step `s` (`‖Z_j‖ ≤ 30 √(log N / (H - j))` for all `j ≤ s`). -/
def IsGoodUpTo {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (ω : PeelOmega A K) (s : ℕ) : Prop :=
  ∀ j ≤ s, matOpNorm (peelZ H A ω j) ≤
    30 * Real.sqrt (Real.log (N : ℝ) / ((H - j : ℕ) : ℝ))

lemma isGoodUpTo_congr_prefix {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (ω₁ ω₂ : PeelOmega A K) (s : ℕ)
    (hpref : ∀ (j : Fin K), j.1 < s → ω₁ j = ω₂ j) :
    IsGoodUpTo H A ω₁ s ↔ IsGoodUpTo H A ω₂ s := by
  unfold IsGoodUpTo peelZ
  refine forall₂_congr fun j hj => ?_
  rw [peelGraph_congr_prefix A ω₁ ω₂ j (fun i hi => hpref i (by omega))]

lemma isGoodUpTo_mono {N K : ℕ} {H : ℕ} {A : SimpleGraph (Fin N)}
    {ω : PeelOmega A K} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (hg : IsGoodUpTo H A ω s₂) :
    IsGoodUpTo H A ω s₁ :=
  fun j hj => hg j (hj.trans hle)

/-- Step-`s` transition probability of the stopped greedy peeling process `Q_A` (`paper.tex` lines 818–822):
    when `IsGoodUpTo H A ω s` and `0 < graphPmCount C_s`, chooses a perfect matching of `C_s` uniformly;
    otherwise freezes by placing probability `1` on `none`. -/
noncomputable def stepProb {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (ω : PeelOmega A K) (s : Fin K) : ℝ := by
  classical
  exact
    if IsGoodUpTo H A ω s.1 ∧ 0 < graphPmCount (peelGraph A ω s.1) then
      match ω s with
      | none => 0
      | some M =>
        if ∀ x : Fin N, (peelGraph A ω s.1).Adj x (M.mate x) then
          (graphPmCount (peelGraph A ω s.1) : ℝ)⁻¹
        else 0
    else
      match ω s with
      | none => 1
      | some _ => 0

lemma stepProb_nonneg {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (ω : PeelOmega A K) (s : Fin K) : 0 ≤ stepProb H A ω s := by
  classical
  unfold stepProb
  split_ifs <;> cases ω s <;> simp
  split_ifs <;> positivity

lemma stepProb_congr_prefix {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (ω₁ ω₂ : PeelOmega A K) (s : Fin K)
    (hpref : ∀ j : Fin K, j.1 ≤ s.1 → ω₁ j = ω₂ j) :
    stepProb H A ω₁ s = stepProb H A ω₂ s := by
  classical
  unfold stepProb
  have hpg := peelGraph_congr_prefix A ω₁ ω₂ s.1 (fun j hj => hpref j hj.le)
  have hgood := isGoodUpTo_congr_prefix H A ω₁ ω₂ s.1 (fun j hj => hpref j hj.le)
  have hs := hpref s le_rfl
  simp only [hpg, hgood, hs]

/-- Subgraph invariant: `peelGraph A ω s ≤ A` for every `ω` and `s`. -/
lemma peelGraph_le_init {N K : ℕ} (A : SimpleGraph (Fin N)) (ω : PeelOmega A K) (s : ℕ) :
    ∀ u v : Fin N, (peelGraph A ω s).Adj u v → A.Adj u v := by
  induction s with
  | zero => intro u v h; exact h
  | succ s ih =>
    intro u v h
    dsimp [peelGraph] at h
    split_ifs at h with hs
    · cases hω : ω ⟨s, hs⟩ with
      | none => rw [hω] at h; exact ih u v h
      | some M => rw [hω] at h; exact ih u v h.1
    · exact ih u v h

/-- For any fixed trajectory `ω` and step `s`, summing `stepProb` over all choices of coordinate `s` equals `1`. -/
lemma sum_stepProb_update_eq_one {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (ω : PeelOmega A K) (s : Fin K) :
    ∑ x : Option (PerfectMatching A), stepProb H A (Function.update ω s x) s = 1 := by
  classical
  have hsame_pref : ∀ x : Option (PerfectMatching A),
      peelGraph A (Function.update ω s x) s.1 = peelGraph A ω s.1 ∧
      (IsGoodUpTo H A (Function.update ω s x) s.1 ↔ IsGoodUpTo H A ω s.1) := fun x =>
    ⟨peelGraph_congr_prefix A _ ω s.1 (fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) _ _),
     isGoodUpTo_congr_prefix H A _ ω s.1 (fun j hj => Function.update_of_ne (Fin.ne_of_lt hj) _ _)⟩
  by_cases hact : IsGoodUpTo H A ω s.1 ∧ 0 < graphPmCount (peelGraph A ω s.1)
  · have hrew : ∀ x : Option (PerfectMatching A),
        stepProb H A (Function.update ω s x) s =
        match x with
        | none => 0
        | some M =>
          if ∀ u : Fin N, (peelGraph A ω s.1).Adj u (M.mate u) then
            (graphPmCount (peelGraph A ω s.1) : ℝ)⁻¹
          else 0 := fun x => by
      unfold stepProb
      simp only [(hsame_pref x).1, (hsame_pref x).2, hact, and_self, ↓reduceIte, Function.update_self]
    simp_rw [hrew]
    rw [Fintype.sum_option, zero_add, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    -- Count of {M : PerfectMatching A | ∀ u, (peelGraph A ω s.1).Adj u (M.mate u)} equals graphPmCount (peelGraph A ω s.1)!
    have hcard : (Finset.univ.filter (fun M : PerfectMatching A =>
        ∀ u : Fin N, (peelGraph A ω s.1).Adj u (M.mate u))).card =
        graphPmCount (peelGraph A ω s.1) := by
      unfold graphPmCount
      symm
      refine Finset.card_bij (fun (M : PerfectMatching (peelGraph A ω s.1)) _ =>
        { mate := M.mate
          involutive := M.involutive
          adj := fun u => peelGraph_le_init A ω s.1 u (M.mate u) (M.adj u) }) ?_ ?_ ?_
      · intro M _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.adj⟩
      · intro M₁ _ M₂ _ hEq
        exact PerfectMatching.ext (congrArg (fun M : PerfectMatching A => M.mate) hEq)
      · intro M hM
        have hadj := (Finset.mem_filter.mp hM).2
        exact ⟨{ mate := M.mate, involutive := M.involutive, adj := hadj }, Finset.mem_univ _, by ext u; rfl⟩
    rw [hcard]
    have hne : (graphPmCount (peelGraph A ω s.1) : ℝ) ≠ 0 := by exact_mod_cast hact.2.ne'
    exact mul_inv_cancel₀ hne
  · have hrew : ∀ x : Option (PerfectMatching A),
        stepProb H A (Function.update ω s x) s = match x with | none => 1 | some _ => 0 := fun x => by
      unfold stepProb
      simp only [(hsame_pref x).1, (hsame_pref x).2, hact, ↓reduceIte, Function.update_self]
    simp_rw [hrew, Fintype.sum_option, Finset.sum_const_zero, add_zero]

/-- Full trajectory probability weight `Q_A(ω) := ∏_{s : Fin K} stepProb H A ω s`. -/
noncomputable def peelWeight {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (ω : PeelOmega A K) : ℝ :=
  ∏ s : Fin K, stepProb H A ω s

lemma peelWeight_nonneg {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N)) (ω : PeelOmega A K) :
    0 ≤ peelWeight H A ω :=
  Finset.prod_nonneg fun s _ => stepProb_nonneg H A ω s

/-- Prefix projection `peelHist s ω : Fin s → Option (PerfectMatching A)` recording steps `0, ..., s - 1`. -/
def peelHist {N K : ℕ} {A : SimpleGraph (Fin N)} (s : ℕ) (hs : s ≤ K)
    (ω : PeelOmega A K) : Fin s → Option (PerfectMatching A) :=
  fun j => ω ⟨j.1, by omega⟩

/-- **Exact Suffix-Collapse Identity:**
    For any `r ≤ K` and any fixed prefix `h : Fin r → Option (PerfectMatching A)`,
    summing `∏_{j ≥ r} stepProb H A ω j` over all extensions `ω` with `peelHist r ω = h` equals `1`! -/
lemma sum_peelWeight_suffix_eq_one {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N))
    (r : ℕ) (hr : r ≤ K) (h : Fin r → Option (PerfectMatching A)) :
    ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist r hr ω = h),
      (∏ s ∈ Finset.univ.filter (fun s : Fin K => r ≤ s.1), stepProb H A ω s) = 1 := by
  classical
  -- Induct downward on d = K - r!
  have hind : ∀ (d : ℕ) (r : ℕ) (hr : r ≤ K) (_hd : K - r = d)
      (h : Fin r → Option (PerfectMatching A)),
      ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist r hr ω = h),
        (∏ s ∈ Finset.univ.filter (fun s : Fin K => r ≤ s.1), stepProb H A ω s) = 1 := by
    intro d
    induction d with
    | zero =>
      intro r hr hd h
      have hrK : r = K := by omega
      subst hrK
      have hemp : Finset.univ.filter (fun s : Fin r => r ≤ s.1) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
      simp_rw [hemp, Finset.prod_empty]
      have hsing : Finset.univ.filter (fun ω : PeelOmega A r => peelHist r le_rfl ω = h) = {h} := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro heq; funext s; exact congrFun heq s
        · rintro rfl; funext s; rfl
      rw [hsing, Finset.sum_singleton]
    | succ d ihd =>
      intro r hr hd h
      have hrlt : r < K := by omega
      let s₀ : Fin K := ⟨r, hrlt⟩
      -- Group ω by x = ω s₀!
      have hmaps : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist r hr ω = h),
          ω s₀ ∈ (Finset.univ : Finset (Option (PerfectMatching A))) := fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      -- Pick a canonical extension ω_base of h!
      let ω_base : PeelOmega A K := fun j => if hj : j.1 < r then h ⟨j.1, hj⟩ else none
      have hbase_hist : peelHist r hr ω_base = h := funext fun j => by
        simp [peelHist, ω_base, j.2]
      have hfiber : ∀ x : Option (PerfectMatching A),
          ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K => peelHist r hr ω = h)).filter (fun ω => ω s₀ = x),
            (∏ s ∈ Finset.univ.filter (fun s : Fin K => r ≤ s.1), stepProb H A ω s) =
          stepProb H A (Function.update ω_base s₀ x) s₀ := by
        intro x
        let h' : Fin (r + 1) → Option (PerfectMatching A) := fun j =>
          if hj : j.1 < r then h ⟨j.1, hj⟩ else x
        have hfilt_eq : (Finset.univ.filter (fun ω : PeelOmega A K => peelHist r hr ω = h)).filter (fun ω => ω s₀ = x) =
            Finset.univ.filter (fun ω : PeelOmega A K => peelHist (r + 1) (by omega) ω = h') := by
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩; funext j
            dsimp [peelHist, h']
            split_ifs with hj
            · exact congrFun h1 ⟨j.1, hj⟩
            · have hjr : j.1 = r := by omega
              have : (⟨j.1, by omega⟩ : Fin K) = s₀ := Fin.ext hjr
              rwa [this]
          · intro h1
            refine ⟨funext fun j => ?_, ?_⟩
            · have := congrFun h1 ⟨j.1, by omega⟩
              simpa [peelHist, h', j.2] using this
            · have := congrFun h1 ⟨r, Nat.lt_succ_self r⟩
              simpa [peelHist, h', s₀] using this
        rw [hfilt_eq]
        have hprod_split : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist (r + 1) (by omega) ω = h'),
            (∏ s ∈ Finset.univ.filter (fun s : Fin K => r ≤ s.1), stepProb H A ω s) =
            stepProb H A (Function.update ω_base s₀ x) s₀ *
              (∏ s ∈ Finset.univ.filter (fun s : Fin K => r + 1 ≤ s.1), stepProb H A ω s) := by
          intro ω hω
          have hh' := (Finset.mem_filter.mp hω).2
          have hset : Finset.univ.filter (fun s : Fin K => r ≤ s.1) =
              insert s₀ (Finset.univ.filter (fun s : Fin K => r + 1 ≤ s.1)) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s₀]
            omega
          have hnot : s₀ ∉ Finset.univ.filter (fun s : Fin K => r + 1 ≤ s.1) := by simp [s₀]
          rw [hset, Finset.prod_insert hnot]
          congr 1
          refine stepProb_congr_prefix H A ω (Function.update ω_base s₀ x) s₀ fun j hj => ?_
          have hjeq := congrFun hh' ⟨j.1, by dsimp [s₀] at hj; omega⟩
          dsimp [peelHist, h'] at hjeq
          by_cases hlt : j.1 < r
          · have hne : j ≠ s₀ := Fin.ne_of_lt hlt
            rw [Function.update_of_ne hne]; simp [ω_base, hlt, hjeq]
          · have hjr : j = s₀ := Fin.ext (by dsimp [s₀] at hj ⊢; omega)
            subst hjr; simp [Function.update_self, hlt, hjeq]
        rw [Finset.sum_congr rfl hprod_split, ← Finset.mul_sum, ihd (r + 1) (by omega) (by omega) h', mul_one]
      rw [Finset.sum_congr rfl (fun x _ => hfiber x)]
      exact sum_stepProb_update_eq_one H A ω_base s₀
  exact hind (K - r) r hr rfl h

/-- Total probability of `peelWeight` is `1`. -/
lemma peelWeight_sum_eq_one {N K : ℕ} (H : ℕ) (A : SimpleGraph (Fin N)) :
    ∑ ω : PeelOmega A K, peelWeight H A ω = 1 := by
  have h := sum_peelWeight_suffix_eq_one H A 0 (Nat.zero_le K) (fun j => Fin.elim0 j)
  have hfilt : Finset.univ.filter (fun ω : PeelOmega A K => peelHist 0 (Nat.zero_le K) ω = fun j => Fin.elim0 j) =
      Finset.univ := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    funext j; exact Fin.elim0 j
  have hprod : Finset.univ.filter (fun s : Fin K => 0 ≤ s.1) = Finset.univ := by
    ext s; simp
  simpa [peelWeight, hfilt, hprod] using h

/-- **Exact Prefix-Fiber Disintegration Identity** (used for BOTH `tropp_matrix_freedman_scalar_var`
    and Step 2 triangle-survival recursion!):
    For any `s : Fin K`, prefix `h : Fin s.1 → Option (PerfectMatching A)`, and ANY vector-valued
    function `F : Option (PerfectMatching A) → E`,
    `∑_{hist s ω = h} peelWeight ω • F (ω s) = (∑_{hist s ω = h} peelWeight ω) • ∑_x stepProb(ω_base[s := x], s) • F x`! -/
lemma peelWeight_fiber_sum {N K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : ℕ) (A : SimpleGraph (Fin N)) (s : Fin K)
    (h : Fin s.1 → Option (PerfectMatching A))
    (ω_base : PeelOmega A K) (hbase : peelHist s.1 s.2.le ω_base = h)
    (F : Option (PerfectMatching A) → E) :
    (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h),
      peelWeight H A ω • F (ω s)) =
    (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h),
      peelWeight H A ω) •
      ∑ x : Option (PerfectMatching A), stepProb H A (Function.update ω_base s x) s • F x := by
  classical
  let prefW : ℝ := ∏ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < s.1), stepProb H A ω_base j
  have hpref_eq : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h),
      (∏ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < s.1), stepProb H A ω j) = prefW := by
    intro ω hω
    have hh := (Finset.mem_filter.mp hω).2
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j.1 < s.1 := (Finset.mem_filter.mp hj).2
    refine stepProb_congr_prefix H A ω ω_base j fun i hi => ?_
    have h1 := congrFun hh ⟨i.1, by omega⟩
    have h2 := congrFun hbase ⟨i.1, by omega⟩
    exact h1.trans h2.symm
  -- First compute total weight of the fiber = prefW!
  have hfib_mass : (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h),
      peelWeight H A ω) = prefW := by
    have hsplit : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h),
        peelWeight H A ω =
          prefW * ∏ j ∈ Finset.univ.filter (fun j : Fin K => s.1 ≤ j.1), stepProb H A ω j := by
      intro ω hω
      unfold peelWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin K => j.1 < s.1),
        hpref_eq ω hω]
      congr 1; refine Finset.prod_congr (by ext j; simp) fun _ _ => rfl
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum,
      sum_peelWeight_suffix_eq_one H A s.1 s.2.le h, mul_one]
  rw [hfib_mass]
  -- Group LHS by x = ω s!
  have hmaps : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h),
      ω s ∈ (Finset.univ : Finset (Option (PerfectMatching A))) := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let h' : Fin (s.1 + 1) → Option (PerfectMatching A) := fun j =>
    if hj : j.1 < s.1 then h ⟨j.1, hj⟩ else x
  have hfilt_eq : (Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h)).filter (fun ω => ω s = x) =
      Finset.univ.filter (fun ω : PeelOmega A K => peelHist (s.1 + 1) s.2 ω = h') := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; funext j; dsimp [peelHist, h']
      split_ifs with hj
      · exact congrFun h1 ⟨j.1, hj⟩
      · have : (⟨j.1, by omega⟩ : Fin K) = s := Fin.ext (by dsimp; omega)
        rwa [this]
    · intro h1
      refine ⟨funext fun j => ?_, ?_⟩
      · have := congrFun h1 ⟨j.1, by omega⟩; simpa [peelHist, h', j.2] using this
      · have := congrFun h1 ⟨s.1, Nat.lt_succ_self _⟩; simpa [peelHist, h'] using this
  rw [hfilt_eq]
  have hterm : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist (s.1 + 1) s.2 ω = h'),
      peelWeight H A ω • F (ω s) =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin K => s.1 + 1 ≤ j.1), stepProb H A ω j)) •
        ((prefW * stepProb H A (Function.update ω_base s x) s) • F x) := by
    intro ω hω
    have hh' := (Finset.mem_filter.mp hω).2
    have hωs : ω s = x := by
      have := congrFun hh' ⟨s.1, Nat.lt_succ_self _⟩; simpa [peelHist, h'] using this
    have hω_in : ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h) := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, funext fun j => ?_⟩
      have := congrFun hh' ⟨j.1, by omega⟩; simpa [peelHist, h', j.2] using this
    have hstep_eq : stepProb H A ω s = stepProb H A (Function.update ω_base s x) s := by
      refine stepProb_congr_prefix H A ω (Function.update ω_base s x) s fun j hj => ?_
      by_cases hlt : j.1 < s.1
      · have hne : j ≠ s := Fin.ne_of_lt hlt
        rw [Function.update_of_ne hne]
        have h1 := congrFun (Finset.mem_filter.mp hω_in).2 ⟨j.1, hlt⟩
        have h2 := congrFun hbase ⟨j.1, hlt⟩
        exact h1.trans h2.symm
      · have hjs : j = s := Fin.ext (by omega)
        subst hjs; rw [Function.update_self]; exact hωs
    have hpw : peelWeight H A ω =
        (∏ j ∈ Finset.univ.filter (fun j : Fin K => s.1 + 1 ≤ j.1), stepProb H A ω j) *
        (prefW * stepProb H A (Function.update ω_base s x) s) := by
      unfold peelWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin K => j.1 < s.1),
        hpref_eq ω hω_in]
      have hge : Finset.univ.filter (fun j : Fin K => ¬ j.1 < s.1) =
          insert s (Finset.univ.filter (fun j : Fin K => s.1 + 1 ≤ j.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hge, Finset.prod_insert (by simp), hstep_eq]; ring
    rw [hpw, hωs, mul_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul,
    sum_peelWeight_suffix_eq_one H A (s.1 + 1) s.2 h', one_smul, smul_smul]

/-! ### Part 2: Operator-Norm, Trace, and Discrete Jensen Helpers -/

/-- `matOpNorm (pmAdjMat M) ≤ 1` for every perfect matching `M`. -/
lemma matOpNorm_pmAdjMat_le_one {N : ℕ} {A : SimpleGraph (Fin N)} (M : PerfectMatching A) :
    matOpNorm (pmAdjMat M) ≤ 1 := by
  refine matOpNorm_le_of_mulVec (pmAdjMat M) zero_le_one fun v => ?_
  have h1 : ∀ i : Fin N, (∑ j : Fin N, pmAdjMat M i j * v j) ^ 2 = (v (M.mate i)) ^ 2 := fun i => by
    rw [Finset.sum_eq_single (M.mate i)]
    · simp [pmAdjMat]
    · intro j _ hj; simp [pmAdjMat, hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h1, one_pow, one_mul]
  exact le_of_eq (Fintype.sum_equiv M.toPerm _ _ (fun _ => rfl))

/-- Matrix of uniform perfect-matching edge marginals of `G`: `P_{xy} = edgeMarginal G x y`. -/
noncomputable def edgeMarginalMat {N : ℕ} (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (edgeMarginal G)

lemma edgeMarginalMat_symm {N : ℕ} (G : SimpleGraph (Fin N)) :
    (edgeMarginalMat G)ᵀ = edgeMarginalMat G := by
  ext x y
  simp only [Matrix.transpose_apply, edgeMarginalMat, Matrix.of_apply, edgeMarginal]
  congr 2
  refine Finset.card_bij (fun M _ => M) (fun M hM => ?_) (fun _ _ _ _ h => h) (fun M hM => ⟨M, ?_, rfl⟩)
  · rw [Finset.mem_filter] at hM ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hM.2, M.involutive]
  · rw [Finset.mem_filter] at hM ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hM.2, M.involutive]

lemma edgeMarginalMat_eq_avg_pmAdjMat {N : ℕ} {A : SimpleGraph (Fin N)}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hGA : ∀ u v, G.Adj u v → A.Adj u v) :
    edgeMarginalMat G =
      ((graphPmCount G : ℝ)⁻¹) •
        ∑ M ∈ Finset.univ.filter (fun M : PerfectMatching A => ∀ u : Fin N, G.Adj u (M.mate u)),
          pmAdjMat M := by
  classical
  ext x y
  simp only [edgeMarginalMat, Matrix.of_apply, edgeMarginal, Matrix.smul_apply, Matrix.sum_apply,
    pmAdjMat, smul_eq_mul, div_eq_inv_mul]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun (M : PerfectMatching G) _ =>
    { mate := M.mate, involutive := M.involutive, adj := fun u => hGA u (M.mate u) (M.adj u) }) ?_ ?_ ?_
  · intro M hM
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.adj⟩, (Finset.mem_filter.mp hM).2⟩
  · intro M₁ _ M₂ _ hEq
    exact PerfectMatching.ext (congrArg (fun M : PerfectMatching A => M.mate) hEq)
  · intro M hM
    have h1 := (Finset.mem_filter.mp hM).1
    have h2 := (Finset.mem_filter.mp hM).2
    have hadj := (Finset.mem_filter.mp h1).2
    exact ⟨{ mate := M.mate, involutive := M.involutive, adj := hadj },
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, by ext u; rfl⟩

lemma matOpNorm_edgeMarginalMat_le_one {N : ℕ} (G : SimpleGraph (Fin N)) (hpm : 0 < graphPmCount G) :
    matOpNorm (edgeMarginalMat G) ≤ 1 := by
  classical
  have h1 : edgeMarginalMat G = ((graphPmCount G : ℝ)⁻¹) • ∑ M : PerfectMatching G, pmAdjMat M := by
    ext x y
    simp only [edgeMarginalMat, Matrix.of_apply, edgeMarginal, Matrix.smul_apply, Matrix.sum_apply,
      pmAdjMat, smul_eq_mul, div_eq_inv_mul]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, matOpNorm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsum_le : matOpNorm (∑ M : PerfectMatching G, pmAdjMat M) ≤ (graphPmCount G : ℝ) := by
    have hgen : ∀ s : Finset (PerfectMatching G), matOpNorm (∑ M ∈ s, pmAdjMat M) ≤ (s.card : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [matOpNorm_zero]
      | @insert M t hMt iht =>
        rw [Finset.sum_insert hMt, Finset.card_insert_of_notMem hMt, Nat.cast_add, Nat.cast_one, add_comm (t.card : ℝ) 1]
        exact (matOpNorm_add_le _ _).trans (add_le_add (matOpNorm_pmAdjMat_le_one M) iht)
    simpa [graphPmCount] using hgen Finset.univ
  calc (graphPmCount G : ℝ)⁻¹ * matOpNorm (∑ M : PerfectMatching G, pmAdjMat M)
      ≤ (graphPmCount G : ℝ)⁻¹ * (graphPmCount G : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hpm.ne')

/-- For a `t`-regular simple graph `C` on `Fin N` (`N ≥ 1`, `t ≥ 1`),
    `matOpNorm (graphAdjMat C) ≤ t` and
    `matOpNorm (centeredAdjMat C t - ((1 / t) • graphAdjMat C - uniformProj N)) ≤ 2 / N`. -/
lemma matOpNorm_graphAdjMat_le_deg {N t : ℕ} (C : SimpleGraph (Fin N)) [DecidableRel C.Adj]
    (hreg : ∀ v : Fin N, C.degree v = t) :
    matOpNorm (graphAdjMat C) ≤ (t : ℝ) := by
  refine matOpNorm_le_of_mulVec (graphAdjMat C) (Nat.cast_nonneg t) fun v => ?_
  -- By Cauchy-Schwarz on each row: (∑_{j ~ i} v j)^2 ≤ t * ∑_{j ~ i} (v j)^2!
  have hrow : ∀ i : Fin N, (∑ j : Fin N, graphAdjMat C i j * v j) ^ 2 ≤
      (t : ℝ) * ∑ j : Fin N, graphAdjMat C i j * (v j) ^ 2 := fun i => by
    have hrew : ∑ j : Fin N, graphAdjMat C i j * v j = ∑ j ∈ C.neighborFinset i, v j := by
      have hf : Finset.univ.filter (fun j => C.Adj i j) = C.neighborFinset i := by
        ext j; simp [SimpleGraph.mem_neighborFinset]
      have hpt : ∀ j : Fin N, graphAdjMat C i j * v j = if C.Adj i j then v j else 0 := fun j => by
        simp [graphAdjMat]
      simp_rw [hpt, ← Finset.sum_filter, hf]
    have hrew2 : ∑ j : Fin N, graphAdjMat C i j * (v j) ^ 2 = ∑ j ∈ C.neighborFinset i, (v j) ^ 2 := by
      have hf : Finset.univ.filter (fun j => C.Adj i j) = C.neighborFinset i := by
        ext j; simp [SimpleGraph.mem_neighborFinset]
      have hpt : ∀ j : Fin N, graphAdjMat C i j * (v j) ^ 2 = if C.Adj i j then (v j) ^ 2 else 0 := fun j => by
        simp [graphAdjMat]
      simp_rw [hpt, ← Finset.sum_filter, hf]
    rw [hrew, hrew2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (C.neighborFinset i) (fun _ => (1 : ℝ)) v
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree, hreg i] at hcs
    exact hcs
  calc ∑ i : Fin N, (∑ j : Fin N, graphAdjMat C i j * v j) ^ 2
      ≤ ∑ i : Fin N, (t : ℝ) * ∑ j : Fin N, graphAdjMat C i j * (v j) ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = (t : ℝ) * ∑ j : Fin N, (∑ i : Fin N, graphAdjMat C i j) * (v j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = (t : ℝ) ^ 2 * ∑ j : Fin N, (v j) ^ 2 := by
        have hcol : ∀ j : Fin N, ∑ i : Fin N, graphAdjMat C i j = (t : ℝ) := fun j => by
          have hf : Finset.univ.filter (fun i => C.Adj i j) = C.neighborFinset j := by
            ext i; simp [SimpleGraph.mem_neighborFinset, C.adj_comm]
          have hpt : ∀ i : Fin N, graphAdjMat C i j = if C.Adj i j then (1 : ℝ) else 0 := fun i => by
            simp [graphAdjMat]
          simp_rw [hpt, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one,
            SimpleGraph.card_neighborFinset_eq_degree, hreg j]
        simp_rw [hcol, ← Finset.mul_sum, ← mul_assoc, sq]

lemma matOpNorm_centeredAdjMat_sub_Z_le {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t)
    (C : SimpleGraph (Fin N)) [DecidableRel C.Adj] (hreg : ∀ v : Fin N, C.degree v = t) :
    matOpNorm (centeredAdjMat C (t : ℝ) - ((1 / (t : ℝ)) • graphAdjMat C - uniformProj N)) ≤
      2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hdiff : centeredAdjMat C (t : ℝ) - ((1 / (t : ℝ)) • graphAdjMat C - uniformProj N) =
      ((N : ℝ)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ) -
      (((N : ℝ) * (t : ℝ))⁻¹) • graphAdjMat C := by
    ext i j
    simp only [centeredAdjMat, graphAdjMat, uniformProj, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte, mul_zero, zero_sub]
      split_ifs <;> field_simp [hN_pos.ne', ht_pos.ne'] <;> ring
  rw [hdiff]
  have h1 := matOpNorm_sub_le (((N : ℝ)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ))
    ((((N : ℝ) * (t : ℝ))⁻¹) • graphAdjMat C)
  rw [matOpNorm_smul, matOpNorm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hN_pos), abs_of_pos (inv_pos.mpr (mul_pos hN_pos ht_pos))] at h1
  have hA : (N : ℝ)⁻¹ * matOpNorm (1 : Matrix (Fin N) (Fin N) ℝ) ≤ (N : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left matOpNorm_one_le (inv_nonneg.mpr hN_pos.le)).trans (le_of_eq (mul_one _))
  have hB : ((N : ℝ) * (t : ℝ))⁻¹ * matOpNorm (graphAdjMat C) ≤ (N : ℝ)⁻¹ := by
    calc ((N : ℝ) * (t : ℝ))⁻¹ * matOpNorm (graphAdjMat C)
        ≤ ((N : ℝ) * (t : ℝ))⁻¹ * (t : ℝ) :=
          mul_le_mul_of_nonneg_left (matOpNorm_graphAdjMat_le_deg C hreg) (by positivity)
      _ = (N : ℝ)⁻¹ := by field_simp [hN_pos.ne', ht_pos.ne']
  linarith [show (2 : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ + (N : ℝ)⁻¹ by ring]

/-- For real symmetric `B`, `tr(B^4) ≤ (matOpNorm B)^2 * tr(B^2)`. -/
lemma trace_pow_four_le_opNorm_sq_mul_trace_sq {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (hB : Bᵀ = B) :
    Matrix.trace (B ^ 4) ≤ (matOpNorm B) ^ 2 * Matrix.trace (B ^ 2) := by
  have hHerm : B.IsHermitian := by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let lam : Fin N → ℝ := hHerm.eigenvalues
  let U : Matrix (Fin N) (Fin N) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hspec : B = U * Matrix.diagonal lam * star U := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hHerm.spectral_theorem
  have hUU : star U * U = 1 := by simp [U]
  have hpow_tr : ∀ v : ℕ, Matrix.trace (B ^ v) = ∑ i : Fin N, lam i ^ v := by
    intro v
    have hpow : B ^ v = U * Matrix.diagonal (fun i => lam i ^ v) * star U := by
      induction v with
      | zero =>
        simp only [pow_zero]
        rw [show Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) = 1 from Matrix.diagonal_one, mul_one]
        simp [U]
      | succ v ih =>
        rw [pow_succ, ih, hspec]
        calc U * Matrix.diagonal (fun i => lam i ^ v) * star U * (U * Matrix.diagonal lam * star U)
            = U * Matrix.diagonal (fun i => lam i ^ v) * (star U * U) * Matrix.diagonal lam * star U := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => lam i ^ v) * Matrix.diagonal lam) * star U := by
              rw [hUU, mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => lam i ^ (v + 1)) * star U := by
              rw [Matrix.diagonal_mul_diagonal]; rfl
    rw [hpow, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have hlam_sq : ∀ i : Fin N, lam i ^ 2 ≤ (matOpNorm B) ^ 2 := by
    intro i
    have heig := hHerm.mulVec_eigenvectorBasis i
    let v : Fin N → ℝ := fun j => (hHerm.eigenvectorBasis i) j
    have hv_norm : ∑ j : Fin N, (v j) ^ 2 = 1 := by
      have h1 := hHerm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ j : Fin N, ‖v j‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hop := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) B) (hHerm.eigenvectorBasis i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hlhs : ∑ j : Fin N, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B (hHerm.eigenvectorBasis i)) j‖ ^ 2 = lam i ^ 2 := by
      have hrew : ∀ j : Fin N, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B (hHerm.eigenvectorBasis i)) j‖ ^ 2 =
          lam i ^ 2 * (v j) ^ 2 := fun j => by
        have hj : (B.mulVec v) j = lam i * v j := by
          have := congrFun heig j; simpa [v, lam, Pi.smul_apply, smul_eq_mul] using this
        change ‖(B.mulVec v) j‖ ^ 2 = lam i ^ 2 * (v j) ^ 2
        rw [hj, Real.norm_eq_abs, sq_abs, mul_pow]
      simp_rw [hrew, ← Finset.mul_sum, hv_norm, mul_one]
    have hrhs : ∑ j : Fin N, ‖(hHerm.eigenvectorBasis i) j‖ ^ 2 = 1 := by
      simpa [v, Real.norm_eq_abs, sq_abs] using hv_norm
    rw [hlhs, hrhs, mul_one] at hsq
    exact hsq
  rw [hpow_tr 4, hpow_tr 2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h4 : lam i ^ 4 = lam i ^ 2 * lam i ^ 2 := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right (hlam_sq i) (sq_nonneg _)

/-- **Elementary Discrete Jensen Inequality for `log (∑ p_i exp(f_i))`**:
    for any finite set `S`, weights `p i ≥ 0` with `P = ∑_{i ∈ S} p i > 0`, and `f : α → ℝ`,
    `Real.log (∑ i ∈ S, p i * Real.exp (f i)) ≥ Real.log P + (∑ i ∈ S, p i * f i) / P`. -/
lemma discrete_jensen_log_exp {α : Type*} (S : Finset α) (p f : α → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hP : 0 < ∑ i ∈ S, p i) :
    Real.log (∑ i ∈ S, p i) + (∑ i ∈ S, p i * f i) / (∑ i ∈ S, p i) ≤
      Real.log (∑ i ∈ S, p i * Real.exp (f i)) := by
  set P : ℝ := ∑ i ∈ S, p i
  set μ : ℝ := (∑ i ∈ S, p i * f i) / P
  have hsum_ge : P * Real.exp μ ≤ ∑ i ∈ S, p i * Real.exp (f i) := by
    have hpt : ∀ i ∈ S, p i * (Real.exp μ * (1 + (f i - μ))) ≤ p i * Real.exp (f i) := fun i hi => by
      refine mul_le_mul_of_nonneg_left ?_ (hp i hi)
      have h1 := Real.add_one_le_exp (f i - μ)
      calc Real.exp μ * (1 + (f i - μ))
          ≤ Real.exp μ * Real.exp (f i - μ) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (f i) := by rw [← Real.exp_add]; congr 1; ring
    have hsum1 : ∑ i ∈ S, p i * (Real.exp μ * (1 + (f i - μ))) = P * Real.exp μ := by
      have hrew : ∀ i ∈ S, p i * (Real.exp μ * (1 + (f i - μ))) =
          Real.exp μ * (p i * (1 - μ) + p i * f i) := fun i _ => by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hμP : P * μ = ∑ i ∈ S, p i * f i := mul_div_cancel₀ _ hP.ne'
      rw [← hμP]; ring
    calc P * Real.exp μ = ∑ i ∈ S, p i * (Real.exp μ * (1 + (f i - μ))) := hsum1.symm
      _ ≤ ∑ i ∈ S, p i * Real.exp (f i) := Finset.sum_le_sum hpt
  have hlog := Real.log_le_log (mul_pos hP (Real.exp_pos μ)) hsum_ge
  rwa [Real.log_mul hP.ne' (Real.exp_pos μ).ne', Real.log_exp] at hlog

/-- Telescoping of `gRate` over `[D + 1, H]`: `∑ r ∈ Icc (D + 1) H, (gRate r - gRate (r - 1)) = gRate H - gRate D`. -/
lemma sum_gRate_diff_Icc {D H : ℕ} (hDH : D ≤ H) :
    ∑ r ∈ Finset.Icc (D + 1) H, (gRate r - gRate (r - 1)) = gRate H - gRate D := by
  have hgen : ∀ k : ℕ, ∑ r ∈ Finset.Icc (D + 1) (D + k), (gRate r - gRate (r - 1)) = gRate (D + k) - gRate D := by
    intro k
    induction k with
    | zero =>
      have : Finset.Icc (D + 1) (D + 0) = ∅ := by ext x; simp
      rw [this]; simp
    | succ m ih =>
      have hIcc : Finset.Icc (D + 1) (D + (m + 1)) = insert (D + m + 1) (Finset.Icc (D + 1) (D + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have h1 : D + m + 1 - 1 = D + m := by omega
      have h2 : D + (m + 1) = D + m + 1 := by omega
      rw [h1, h2]; ring
  have hk : H = D + (H - D) := by omega
  conv_lhs => rw [hk]
  conv_rhs => rw [hk]
  exact hgen (H - D)

/-- Harmonic squared tail bound: `∑ r ∈ Icc (D + 1) H, 1 / r^2 ≤ 2 / D` for `1 ≤ D ≤ H`. -/
lemma sum_inv_sq_Icc_le {D H : ℕ} (hD : 1 ≤ D) (hDH : D ≤ H) :
    ∑ r ∈ Finset.Icc (D + 1) H, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 2 / (D : ℝ) := by
  have hgen : ∀ k : ℕ, ∑ r ∈ Finset.Icc (D + 1) (D + k), (1 : ℝ) / ((r : ℝ) ^ 2) ≤
      1 / (D : ℝ) - 1 / ((D + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      have : Finset.Icc (D + 1) (D + 0) = ∅ := by ext x; simp
      rw [this]; simp
    | succ m ih =>
      have hIcc : Finset.Icc (D + 1) (D + (m + 1)) = insert (D + m + 1) (Finset.Icc (D + 1) (D + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 : (0 : ℝ) < ((D + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < ((D + m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (1 : ℝ) / ((D + m + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / ((D + m : ℕ) : ℝ) - 1 / ((D + m + 1 : ℕ) : ℝ) := by
        rw [show 1 / ((D + m : ℕ) : ℝ) - 1 / ((D + m + 1 : ℕ) : ℝ) =
          1 / (((D + m : ℕ) : ℝ) * ((D + m + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [h1.ne', h2.ne']; ring]
        exact one_div_le_one_div_of_le (mul_pos h1 h2) (by push_cast; nlinarith)
      have hcast : ((D + (m + 1) : ℕ) : ℝ) = ((D + m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; linarith
  have hk : H = D + (H - D) := by omega
  have h1 := hgen (H - D)
  rw [← hk] at h1
  have hH_pos : (0 : ℝ) ≤ 1 / (H : ℝ) := by positivity
  have hD_pos : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
  rw [show (2 : ℝ) / (D : ℝ) = 1 / (D : ℝ) + 1 / (D : ℝ) by ring]
  linarith

section PeelSteps
open scoped Classical

set_option maxHeartbeats 1600000 in
private lemma peel_step1_fail_bound
    {N H D : ℕ} (A : SimpleGraph (Fin N)) [DecidableRel A.Adj]
    {C_spec C_marg C_p34 : ℝ}
    (hCmarg_pos : 0 < C_marg) (hCspec : 0 < C_spec)
    (hN_100 : 100 ≤ N) (hD_ge100 : (100 : ℝ) ≤ (D : ℝ))
    (hD_ge100_nat : 100 ≤ D) (hD_lt_H : D + 4 ≤ H)
    (hD_ge_Cmarg2 : C_marg ^ 2 ≤ (D : ℝ))
    (hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ))
    (hsqrt_logN_D : Real.sqrt (Real.log (N : ℝ) / (D : ℝ)) ≤ 1 / 300)
    (hCspec_le_log : C_spec ≤ Real.sqrt (Real.log (N : ℝ)))
    (hA_spec : matOpNorm (graphAdjMat A - (H : ℝ) • uniformProj N) ≤ C_spec * Real.sqrt (H : ℝ))
    (hdeg_active : ∀ (ω : PeelOmega A (H - D)) (s : ℕ), s ≤ H - D →
      0 < peelWeight H A ω → IsGoodUpTo H A ω s →
      (∀ j ≤ s, ∀ v : Fin N, (peelGraph A ω j).degree v = H - j))
    (hgood_props : ∀ (ω : PeelOmega A (H - D)) (s : Fin (H - D)),
      (∀ v : Fin N, (peelGraph A ω s.1).degree v = H - s.1) →
      IsGoodUpTo H A ω s.1 →
      0 < graphPmCount (peelGraph A ω s.1) ∧
      matOpNorm (edgeMarginalMat (peelGraph A ω s.1) -
          (1 / ((H - s.1 : ℕ) : ℝ)) • graphAdjMat (peelGraph A ω s.1)) ≤
        C_marg / ((H - s.1 : ℕ) : ℝ) ∧
      (∀ x y : Fin N, (peelGraph A ω s.1).Adj x y →
        |edgeMarginal (peelGraph A ω s.1) x y - 1 / ((H - s.1 : ℕ) : ℝ)| ≤
          C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2) ∧
      |Real.log (graphPmCount (peelGraph A ω s.1) : ℝ) -
        ((N : ℝ) * (gRate (H - s.1) - gRate (H - s.1 - 1)) -
          (1 / 6 : ℝ) * Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3))| ≤
        C_p34 * (1 + (N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2 +
          Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 4))) :
    ∀ (r_idx : ℕ), 1 ≤ r_idx → r_idx ≤ H - D →
      ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A (H - D) =>
        IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx), peelWeight H A ω ≤
      2 * (N : ℝ) * Real.exp (-40 * Real.log (N : ℝ)) := by
  classical
  let K : ℕ := H - D
  have hNR_ge100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_100
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  -- #### Step 1: Matrix Freedman Concentration (`ℙ_{Q_A}(¬ IsGoodUpTo K) ≤ 1 / 2`)
  -- Define stopped martingale increments X s ω (for s : Fin K):
  -- active at s means: IsGoodUpTo s ∧ (∀ v, deg(C_s, v) = H - s) ∧ 0 < graphPmCount C_s ∧ ω s = some M (with M ⊆ C_s)!
  -- Even simpler: since stepProb vanishes outside active choices, define:
  let isActive (ω : PeelOmega A K) (s : Fin K) : Prop :=
    IsGoodUpTo H A ω s.1 ∧ (∀ v : Fin N, (peelGraph A ω s.1).degree v = H - s.1) ∧
    0 < graphPmCount (peelGraph A ω s.1)
  let X_inc (s : Fin K) (ω : PeelOmega A K) : Matrix (Fin N) (Fin N) ℝ :=
    if isActive ω s then
      match ω s with
      | none => 0
      | some M =>
        if ∀ u : Fin N, (peelGraph A ω s.1).Adj u (M.mate u) then
          (-(1 / (((H - s.1 : ℕ) - 1 : ℕ) : ℝ))) • (pmAdjMat M - edgeMarginalMat (peelGraph A ω s.1))
        else 0
    else 0
  let mu_inc (s : Fin K) (ω : PeelOmega A K) : Matrix (Fin N) (Fin N) ℝ :=
    if isActive ω s then
      (-(1 / (((H - s.1 : ℕ) - 1 : ℕ) : ℝ))) •
        (edgeMarginalMat (peelGraph A ω s.1) - (1 / ((H - s.1 : ℕ) : ℝ)) • graphAdjMat (peelGraph A ω s.1))
    else 0
  -- Bound the first-failure probability at EVERY target step r_idx ∈ {1, ..., K} via Tropp Matrix Freedman!
  have hfail_step : ∀ (r_idx : ℕ) (hr_pos : 1 ≤ r_idx) (hr_le : r_idx ≤ K),
      ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K =>
        IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx), peelWeight H A ω ≤
      2 * (N : ℝ) * Real.exp (-40 * Real.log (N : ℝ)) := by
    intro r_idx hr_pos hr_le
    let t_tgt : ℕ := H - r_idx
    have ht_tgt_ge_D : D ≤ t_tgt := by dsimp [t_tgt, K] at hr_le ⊢; omega
    have ht_tgt_pos : (0 : ℝ) < (t_tgt : ℝ) := by
      have : (D : ℝ) ≤ (t_tgt : ℝ) := by exact_mod_cast ht_tgt_ge_D
      linarith
    -- Show that on {ω | peelWeight ω > 0 ∧ IsGoodUpTo (r_idx - 1) ∧ ¬ IsGoodUpTo r_idx},
    -- we have 28 * √(log N / t_tgt) ≤ matOpNorm (∑ j : Fin r_idx, X_inc ⟨j.1, _⟩ ω)!
    let Xr : Fin r_idx → PeelOmega A K → Matrix (Fin N) (Fin N) ℝ :=
      fun j ω => X_inc ⟨j.1, by omega⟩ ω
    have hfail_sub : ∀ ω : PeelOmega A K,
        0 < peelWeight H A ω → IsGoodUpTo H A ω (r_idx - 1) → ¬ IsGoodUpTo H A ω r_idx →
        28 * Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ)) ≤ matOpNorm (∑ j : Fin r_idx, Xr j ω) := by
      intro ω hpw hgood_prev hnot_good
      -- Since IsGoodUpTo (r_idx - 1) holds, ¬ IsGoodUpTo r_idx means ‖peelZ r_idx‖ > 30 √(log N / t_tgt)!
      have hZ_big : 30 * Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ)) < matOpNorm (peelZ H A ω r_idx) := by
        by_contra hle; push Not at hle
        apply hnot_good; intro j hj
        by_cases hjeq : j = r_idx
        · subst hjeq; exact hle
        · exact hgood_prev j (by omega)
      -- Telescope peelZ r_idx - peelZ 0 = ∑_{j < r_idx} (Xr j ω + mu_inc ⟨j, _⟩ ω)!
      have hdeg_prev := hdeg_active ω (r_idx - 1) (by omega) hpw hgood_prev
      have hstep_eq : ∀ j : Fin r_idx,
          peelZ H A ω (j.1 + 1) - peelZ H A ω j.1 = Xr j ω + mu_inc ⟨j.1, by omega⟩ ω := by
        intro j
        have hjK : j.1 < K := by omega
        have hgood_j : IsGoodUpTo H A ω j.1 := isGoodUpTo_mono (by omega) hgood_prev
        have hreg_j : ∀ v : Fin N, (peelGraph A ω j.1).degree v = H - j.1 := hdeg_prev j.1 (by omega)
        have hpm_j := (hgood_props ω ⟨j.1, hjK⟩ hreg_j hgood_j).1
        have hact_j : isActive ω ⟨j.1, hjK⟩ := ⟨hgood_j, hreg_j, hpm_j⟩
        have hsp_pos : 0 < stepProb H A ω ⟨j.1, hjK⟩ := by
          by_contra hle; push Not at hle
          have h0 : stepProb H A ω ⟨j.1, hjK⟩ = 0 := le_antisymm hle (stepProb_nonneg H A ω _)
          have hpw0 : peelWeight H A ω = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨j.1, hjK⟩) h0
          linarith
        unfold stepProb at hsp_pos
        simp only [hgood_j, hpm_j, and_self, ↓reduceIte] at hsp_pos
        rcases hωj : ω ⟨j.1, hjK⟩ with _ | M
        · rw [hωj] at hsp_pos; linarith
        · rw [hωj] at hsp_pos
          have hM_in : ∀ u : Fin N, (peelGraph A ω j.1).Adj u (M.mate u) := by
            by_contra hnot; simp only [hnot, ↓reduceIte] at hsp_pos; linarith
          have hG_next : graphAdjMat (peelGraph A ω (j.1 + 1)) =
              graphAdjMat (peelGraph A ω j.1) - pmAdjMat M := by
            dsimp [peelGraph]; simp only [hjK, ↓reduceDIte, hωj]
            exact graphAdjMat_removeMatching (peelGraph A ω j.1) M hM_in
          have ht1 : H - (j.1 + 1) = (H - j.1) - 1 := by omega
          have ht_pos : (0 : ℝ) < ((H - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [K] at hjK; omega)
          have ht1_pos : (0 : ℝ) < (((H - j.1) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [K] at hjK; omega)
          have hcast : (((H - j.1) - 1 : ℕ) : ℝ) = ((H - j.1 : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by dsimp [K] at hjK; omega)]; push_cast; ring
          dsimp [Xr, X_inc, mu_inc]
          simp only [hact_j, ↓reduceIte, hωj, hM_in, implies_true]
          dsimp [peelZ]
          rw [hG_next, ht1]
          ext a b
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hcast]
          have hne1 : ((H - j.1 : ℕ) : ℝ) - 1 ≠ 0 := by rw [← hcast]; exact ht1_pos.ne'
          field_simp [ht_pos.ne', hne1]; ring
      have htelesc : peelZ H A ω r_idx =
          peelZ H A ω 0 + (∑ j : Fin r_idx, Xr j ω) + (∑ j : Fin r_idx, mu_inc ⟨j.1, by omega⟩ ω) := by
        have hsum_diff : ∀ n : ℕ, n ≤ r_idx →
            peelZ H A ω n - peelZ H A ω 0 =
              ∑ j ∈ Finset.univ.filter (fun j : Fin r_idx => j.1 < n),
                (peelZ H A ω (j.1 + 1) - peelZ H A ω j.1) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            have hfilt : Finset.univ.filter (fun j : Fin r_idx => j.1 < n + 1) =
                insert ⟨n, hn⟩ (Finset.univ.filter (fun j : Fin r_idx => j.1 < n)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_insert (by simp), ← ihn (by omega)]; abel
        have h1 := hsum_diff r_idx le_rfl
        have huniv : Finset.univ.filter (fun j : Fin r_idx => j.1 < r_idx) = Finset.univ := by
          ext j; simp
        rw [huniv] at h1
        simp_rw [hstep_eq, Finset.sum_add_distrib] at h1
        rw [add_assoc, ← h1]; abel
      -- Bound ‖peelZ 0‖ ≤ √(log N / t_tgt) and ∑ ‖mu_inc‖ ≤ √(log N / t_tgt)!
      have hZ0_le : matOpNorm (peelZ H A ω 0) ≤ Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ)) := by
        dsimp [peelZ, peelGraph]
        have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrew : (1 / (H : ℝ)) • graphAdjMat A - uniformProj N =
            (1 / (H : ℝ)) • (graphAdjMat A - (H : ℝ) • uniformProj N) := by
          rw [smul_sub, smul_smul]; field_simp [hH_pos.ne']; simp
        rw [hrew, matOpNorm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have ht_le_H : (t_tgt : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le H r_idx)
        calc (1 / (H : ℝ)) * matOpNorm (graphAdjMat A - (H : ℝ) • uniformProj N)
            ≤ (1 / (H : ℝ)) * (C_spec * Real.sqrt (H : ℝ)) := mul_le_mul_of_nonneg_left hA_spec (by positivity)
          _ = C_spec / Real.sqrt (H : ℝ) := by
              have hsq := Real.mul_self_sqrt hH_pos.le
              field_simp [hH_pos.ne', (Real.sqrt_pos.mpr hH_pos).ne']; exact Real.sq_sqrt hH_pos.le
          _ ≤ Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (H : ℝ) :=
              div_le_div_of_nonneg_right hCspec_le_log (Real.sqrt_nonneg _)
          _ = Real.sqrt (Real.log (N : ℝ) / (H : ℝ)) := (Real.sqrt_div (by linarith) _).symm
          _ ≤ Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ)) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by linarith) ht_tgt_pos ht_le_H)
      have hmu_le : matOpNorm (∑ j : Fin r_idx, mu_inc ⟨j.1, by omega⟩ ω) ≤
          Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ)) := by
        have hgen : ∀ s : Finset (Fin r_idx),
            matOpNorm (∑ j ∈ s, mu_inc ⟨j.1, by omega⟩ ω) ≤
              ∑ j ∈ s, matOpNorm (mu_inc ⟨j.1, by omega⟩ ω) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [matOpNorm_zero]
          | @insert j t hjt iht =>
            rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
            exact (matOpNorm_add_le _ _).trans (add_le_add le_rfl iht)
        have hpt : ∀ j : Fin r_idx, matOpNorm (mu_inc ⟨j.1, by omega⟩ ω) ≤
            C_marg * (1 / (((H - j.1) - 1 : ℕ) : ℝ) - 1 / ((H - j.1 : ℕ) : ℝ)) := by
          intro j
          have hjK : j.1 < K := by omega
          have hgood_j : IsGoodUpTo H A ω j.1 := isGoodUpTo_mono (by omega) hgood_prev
          have hreg_j : ∀ v : Fin N, (peelGraph A ω j.1).degree v = H - j.1 := hdeg_prev j.1 (by omega)
          have ⟨hpm_j, hop_marg, _, _⟩ := hgood_props ω ⟨j.1, hjK⟩ hreg_j hgood_j
          have hact_j : isActive ω ⟨j.1, hjK⟩ := ⟨hgood_j, hreg_j, hpm_j⟩
          dsimp [mu_inc]; simp only [hact_j, ↓reduceIte]
          have ht1_pos : (0 : ℝ) < (((H - j.1) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [K] at hjK; omega)
          have ht_pos : (0 : ℝ) < ((H - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [K] at hjK; omega)
          rw [matOpNorm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
          calc (1 / (((H - j.1) - 1 : ℕ) : ℝ)) *
                matOpNorm (edgeMarginalMat (peelGraph A ω j.1) - (1 / ((H - j.1 : ℕ) : ℝ)) • graphAdjMat (peelGraph A ω j.1))
              ≤ (1 / (((H - j.1) - 1 : ℕ) : ℝ)) * (C_marg / ((H - j.1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hop_marg (by positivity)
            _ = C_marg * (1 / (((H - j.1) - 1 : ℕ) : ℝ) - 1 / ((H - j.1 : ℕ) : ℝ)) := by
                have hcast : (((H - j.1) - 1 : ℕ) : ℝ) = ((H - j.1 : ℕ) : ℝ) - 1 := by
                  rw [Nat.cast_sub (by dsimp [K] at hjK; omega)]; push_cast; ring
                rw [hcast]; field_simp [ht_pos.ne', show ((H - j.1 : ℕ) : ℝ) - 1 ≠ 0 by rw [← hcast]; exact ht1_pos.ne']; ring
        -- Telescope ∑_{j < r_idx} (1 / (H - j - 1) - 1 / (H - j)) = 1 / t_tgt - 1 / H ≤ 1 / t_tgt!
        have htele : ∀ n : ℕ, n ≤ r_idx →
            ∑ j ∈ Finset.univ.filter (fun j : Fin r_idx => j.1 < n),
              (1 / (((H - j.1) - 1 : ℕ) : ℝ) - 1 / ((H - j.1 : ℕ) : ℝ)) =
              1 / ((H - n : ℕ) : ℝ) - 1 / (H : ℝ) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            have hfilt : Finset.univ.filter (fun j : Fin r_idx => j.1 < n + 1) =
                insert ⟨n, hn⟩ (Finset.univ.filter (fun j : Fin r_idx => j.1 < n)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_insert (by simp), ihn (by omega), show (H - n) - 1 = H - (n + 1) by omega]; ring
        have hsum_le : ∑ j : Fin r_idx, matOpNorm (mu_inc ⟨j.1, by omega⟩ ω) ≤ C_marg / (t_tgt : ℝ) := by
          calc ∑ j : Fin r_idx, matOpNorm (mu_inc ⟨j.1, by omega⟩ ω)
              ≤ ∑ j : Fin r_idx, C_marg * (1 / (((H - j.1) - 1 : ℕ) : ℝ) - 1 / ((H - j.1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun j _ => hpt j
            _ = C_marg * (1 / (t_tgt : ℝ) - 1 / (H : ℝ)) := by
                rw [← Finset.mul_sum]
                have huniv : Finset.univ.filter (fun j : Fin r_idx => j.1 < r_idx) = Finset.univ := by ext j; simp
                rw [← huniv, htele r_idx le_rfl]
            _ ≤ C_marg / (t_tgt : ℝ) := by
                have : 0 ≤ C_marg / (H : ℝ) := by positivity
                linarith [show C_marg * (1 / (t_tgt : ℝ) - 1 / (H : ℝ)) = C_marg / (t_tgt : ℝ) - C_marg / (H : ℝ) by ring]
        have hCm_le : C_marg / (t_tgt : ℝ) ≤ Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ)) := by
          rw [Real.le_sqrt (by positivity) (by positivity), div_pow, div_le_div_iff₀ (sq_pos_of_pos ht_tgt_pos) ht_tgt_pos]
          have hD_le_t : (D : ℝ) ≤ (t_tgt : ℝ) := by exact_mod_cast ht_tgt_ge_D
          nlinarith [hD_ge_Cmarg2, hlogN_ge1]
        exact (hgen Finset.univ).trans (hsum_le.trans hCm_le)
      have htri := (matOpNorm_add_le (peelZ H A ω 0 + ∑ j : Fin r_idx, Xr j ω)
        (∑ j : Fin r_idx, mu_inc ⟨j.1, by omega⟩ ω)).trans
        (add_le_add (matOpNorm_add_le (peelZ H A ω 0) (∑ j : Fin r_idx, Xr j ω)) le_rfl)
      rw [← htelesc] at htri
      linarith
    -- Now apply `tropp_matrix_freedman_scalar_var` to `Xr`!
    let hist_r : ∀ j : Fin r_idx, PeelOmega A K → (Fin j.1 → Option (PerfectMatching A)) :=
      fun j ω => peelHist j.1 (by omega) ω
    have hXr_herm : ∀ j ω, (Xr j ω).IsHermitian := by
      intro j ω
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp [Xr, X_inc]
      split_ifs
      · rcases ω ⟨j.1, by omega⟩ with _ | M
        · simp
        · dsimp only; split_ifs
          · rw [Matrix.transpose_smul, Matrix.transpose_sub, pmAdjMat_symm, edgeMarginalMat_symm]
          · simp
      · simp
    have hXr_adapt : ∀ (k : Fin r_idx) (ω₁ ω₂ : PeelOmega A K),
        hist_r k ω₁ = hist_r k ω₂ →
        (∑ j ∈ Finset.univ.filter (fun j : Fin r_idx => j.1 < k.1), Xr j ω₁) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin r_idx => j.1 < k.1), Xr j ω₂) := by
      intro k ω₁ ω₂ hEq
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      have hpref : ∀ i : Fin K, i.1 ≤ j.1 → ω₁ i = ω₂ i := fun i hi => by
        have := congrFun hEq ⟨i.1, by omega⟩
        simpa [hist_r, peelHist] using this
      have hpg := peelGraph_congr_prefix A ω₁ ω₂ j.1 (fun i hi => hpref i hi.le)
      have hgood := isGoodUpTo_congr_prefix H A ω₁ ω₂ j.1 (fun i hi => hpref i hi.le)
      have hdeg : ∀ v : Fin N, (peelGraph A ω₁ j.1).degree v = (peelGraph A ω₂ j.1).degree v := fun v => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hpg]
      have hω := hpref ⟨j.1, by omega⟩ le_rfl
      dsimp [Xr, X_inc, isActive]; simp only [hpg, hgood, hω, hdeg]
    have hXr_mean : ∀ (k : Fin r_idx) (h : Fin k.1 → Option (PerfectMatching A)),
        ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => hist_r k ω = h),
          peelWeight H A ω • Xr k ω = 0 := by
      intro k h
      by_cases hex : ∃ ω₀ : PeelOmega A K, peelHist k.1 (by omega) ω₀ = h
      · obtain ⟨ω₀, hω₀⟩ := hex
        let sk : Fin K := ⟨k.1, by omega⟩
        -- Notice Xr k ω depends ONLY on ω sk (given prefix h)!
        let G_k := peelGraph A ω₀ k.1
        let F_k : Option (PerfectMatching A) → Matrix (Fin N) (Fin N) ℝ := fun x =>
          if isActive ω₀ sk then
            match x with
            | none => 0
            | some M =>
              if ∀ u : Fin N, G_k.Adj u (M.mate u) then
                (-(1 / (((H - k.1 : ℕ) - 1 : ℕ) : ℝ))) • (pmAdjMat M - edgeMarginalMat G_k)
              else 0
          else 0
        have hrew : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist k.1 (by omega) ω = h),
            peelWeight H A ω • Xr k ω = peelWeight H A ω • F_k (ω sk) := fun ω hω => by
          have hh := (Finset.mem_filter.mp hω).2
          have hpref : ∀ i : Fin K, i.1 < k.1 → ω i = ω₀ i := fun i hi => by
            exact (congrFun hh ⟨i.1, hi⟩).trans (congrFun hω₀ ⟨i.1, hi⟩).symm
          have hpg := peelGraph_congr_prefix A ω ω₀ k.1 hpref
          have hgood := isGoodUpTo_congr_prefix H A ω ω₀ k.1 hpref
          have hdeg : ∀ v : Fin N, (peelGraph A ω k.1).degree v = (peelGraph A ω₀ k.1).degree v := fun v => by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hpg]
          dsimp [Xr, X_inc, F_k, isActive, G_k, sk]; simp only [hpg, hgood, hdeg]
        rw [Finset.sum_congr rfl hrew, peelWeight_fiber_sum H A sk h ω₀ hω₀ F_k]
        -- Show inner weighted sum of F_k is 0!
        have hinner0 : ∑ x : Option (PerfectMatching A),
            stepProb H A (Function.update ω₀ sk x) sk • F_k x = 0 := by
          by_cases hact : isActive ω₀ sk
          · have hsp : ∀ x : Option (PerfectMatching A),
                stepProb H A (Function.update ω₀ sk x) sk =
                match x with
                | none => 0
                | some M => if ∀ u : Fin N, G_k.Adj u (M.mate u) then (graphPmCount G_k : ℝ)⁻¹ else 0 := fun x => by
              have hpg := peelGraph_congr_prefix A (Function.update ω₀ sk x) ω₀ k.1
                (fun i hi => Function.update_of_ne (Fin.ne_of_lt hi) _ _)
              have hgood := isGoodUpTo_congr_prefix H A (Function.update ω₀ sk x) ω₀ k.1
                (fun i hi => Function.update_of_ne (Fin.ne_of_lt hi) _ _)
              unfold stepProb; simp only [sk, hpg, hgood, hact.1, hact.2.2, and_self, ↓reduceIte, Function.update_self, G_k]
            simp_rw [hsp]
            rw [Fintype.sum_option, zero_smul, zero_add]
            have hterm : ∀ M : PerfectMatching A,
                (if ∀ u : Fin N, G_k.Adj u (M.mate u) then (graphPmCount G_k : ℝ)⁻¹ else 0) • F_k (some M) =
                if ∀ u : Fin N, G_k.Adj u (M.mate u) then
                  (-(1 / (((H - k.1 : ℕ) - 1 : ℕ) : ℝ))) •
                    ((graphPmCount G_k : ℝ)⁻¹ • (pmAdjMat M - edgeMarginalMat G_k))
                else 0 := fun M => by
              dsimp [F_k]; simp only [hact, ↓reduceIte]
              split_ifs
              · rw [smul_smul, smul_smul]; congr 1; ring
              · simp
            simp_rw [hterm, ← Finset.sum_filter, ← Finset.smul_sum, Finset.sum_sub_distrib,
              Finset.sum_const]
            have hcard_filt : (Finset.univ.filter (fun M : PerfectMatching A => ∀ u : Fin N, G_k.Adj u (M.mate u))).card =
                graphPmCount G_k := by
              unfold graphPmCount; symm
              refine Finset.card_bij (fun (M : PerfectMatching G_k) _ =>
                { mate := M.mate, involutive := M.involutive,
                  adj := fun u => peelGraph_le_init A ω₀ k.1 u (M.mate u) (M.adj u) }) ?_ ?_ ?_
              · intro M _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.adj⟩
              · intro M₁ _ M₂ _ hEq
                exact PerfectMatching.ext (congrArg (fun M : PerfectMatching A => M.mate) hEq)
              · intro M hM
                exact ⟨{ mate := M.mate, involutive := M.involutive, adj := (Finset.mem_filter.mp hM).2 },
                  Finset.mem_univ _, by ext u; rfl⟩
            have havg := edgeMarginalMat_eq_avg_pmAdjMat G_k (peelGraph_le_init A ω₀ k.1)
            rw [smul_sub, ← havg, ← Nat.cast_smul_eq_nsmul ℝ, hcard_filt, smul_smul,
              inv_mul_cancel₀ (by exact_mod_cast hact.2.2.ne'), one_smul, sub_self, smul_zero]
          · refine Finset.sum_eq_zero fun x _ => by simp [F_k, hact]
        rw [hinner0, smul_zero]
      · have hemp : Finset.univ.filter (fun ω : PeelOmega A K => hist_r k ω = h) = ∅ := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h1; exact hex ⟨ω, h1⟩
        rw [hemp, Finset.sum_empty]
    let R_f : ℝ := 4 / (t_tgt : ℝ)
    have hR_pos : 0 < R_f := by positivity
    have hXr_bd : ∀ j ω, matOpNorm (Xr j ω) ≤ R_f := by
      intro j ω
      dsimp [Xr, X_inc]
      split_ifs with hact
      · rcases ω ⟨j.1, by omega⟩ with _ | M
        · simp [matOpNorm_zero]; positivity
        · dsimp only; split_ifs
          · have ht1_pos : (0 : ℝ) < (((H - j.1) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp [K] at hr_le; omega)
            rw [matOpNorm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
            have hsub : matOpNorm (pmAdjMat M - edgeMarginalMat (peelGraph A ω j.1)) ≤ 2 := by
              linarith [matOpNorm_sub_le (pmAdjMat M) (edgeMarginalMat (peelGraph A ω j.1)),
                matOpNorm_pmAdjMat_le_one M, matOpNorm_edgeMarginalMat_le_one (peelGraph A ω j.1) hact.2.2]
            have ht1_ge : (t_tgt : ℝ) ≤ (((H - j.1) - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show t_tgt ≤ (H - j.1) - 1 by dsimp [t_tgt]; omega)
            calc (1 / (((H - j.1) - 1 : ℕ) : ℝ)) * matOpNorm (pmAdjMat M - edgeMarginalMat (peelGraph A ω j.1))
                ≤ (1 / (t_tgt : ℝ)) * 2 :=
                  mul_le_mul (one_div_le_one_div_of_le ht_tgt_pos ht1_ge) hsub (matOpNorm_nonneg _) (by positivity)
              _ ≤ 4 / (t_tgt : ℝ) := by
                  rw [one_div, show (4 : ℝ) / (t_tgt : ℝ) = 4 * (t_tgt : ℝ)⁻¹ by ring]
                  linarith [inv_pos.mpr ht_tgt_pos]
          · simp [matOpNorm_zero]; positivity
      · simp [matOpNorm_zero]; positivity
    let v_f : Fin r_idx → ℝ := fun j => 1 / (((H - j.1) - 1 : ℕ) : ℝ) ^ 2
    have hv_nn : ∀ j, 0 ≤ v_f j := fun _ => by positivity
    have hXr_var : ∀ (k : Fin r_idx) (h : Fin k.1 → Option (PerfectMatching A)),
        let fib := Finset.univ.filter (fun ω : PeelOmega A K => hist_r k ω = h)
        ((v_f k * ∑ ω ∈ fib, peelWeight H A ω) • (1 : Matrix (Fin N) (Fin N) ℝ) -
          ∑ ω ∈ fib, peelWeight H A ω • (Xr k ω) ^ 2).PosSemidef := by
      intro k h fib
      by_cases hex : ∃ ω₀ : PeelOmega A K, peelHist k.1 (by omega) ω₀ = h
      · obtain ⟨ω₀, hω₀⟩ := hex
        let sk : Fin K := ⟨k.1, by omega⟩
        let G_k := peelGraph A ω₀ k.1
        let F2_k : Option (PerfectMatching A) → Matrix (Fin N) (Fin N) ℝ := fun x =>
          if isActive ω₀ sk then
            match x with
            | none => 0
            | some M =>
              if ∀ u : Fin N, G_k.Adj u (M.mate u) then
                ((-(1 / (((H - k.1 : ℕ) - 1 : ℕ) : ℝ))) • (pmAdjMat M - edgeMarginalMat G_k)) ^ 2
              else 0
          else 0
        have hrew : ∀ ω ∈ fib, peelWeight H A ω • (Xr k ω) ^ 2 = peelWeight H A ω • F2_k (ω sk) := fun ω hω => by
          have hh := (Finset.mem_filter.mp hω).2
          have hpref : ∀ i : Fin K, i.1 < k.1 → ω i = ω₀ i := fun i hi =>
            (congrFun hh ⟨i.1, hi⟩).trans (congrFun hω₀ ⟨i.1, hi⟩).symm
          have hpg := peelGraph_congr_prefix A ω ω₀ k.1 hpref
          have hgood := isGoodUpTo_congr_prefix H A ω ω₀ k.1 hpref
          have hdeg : ∀ v : Fin N, (peelGraph A ω k.1).degree v = (peelGraph A ω₀ k.1).degree v := fun v => by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hpg]
          dsimp [Xr, X_inc, F2_k, isActive, G_k, sk]; simp only [hpg, hgood, hdeg]
          split_ifs
          · rcases ω ⟨k.1, by omega⟩ with _ | M
            · simp
            · dsimp only; split_ifs <;> simp
          · simp
        rw [Finset.sum_congr rfl hrew, peelWeight_fiber_sum H A sk h ω₀ hω₀ F2_k, mul_comm (v_f k),
          ← smul_smul, ← smul_sub]
        refine Matrix.PosSemidef.smul ?_ (Finset.sum_nonneg fun ω _ => peelWeight_nonneg H A ω)
        -- Show (v_f k • 1 - ∑ x, stepProb • F2_k x).PosSemidef!
        by_cases hact : isActive ω₀ sk
        · have hsp : ∀ x : Option (PerfectMatching A),
              stepProb H A (Function.update ω₀ sk x) sk =
              match x with
              | none => 0
              | some M => if ∀ u : Fin N, G_k.Adj u (M.mate u) then (graphPmCount G_k : ℝ)⁻¹ else 0 := fun x => by
            have hpg := peelGraph_congr_prefix A (Function.update ω₀ sk x) ω₀ k.1
              (fun i hi => Function.update_of_ne (Fin.ne_of_lt hi) _ _)
            have hgood := isGoodUpTo_congr_prefix H A (Function.update ω₀ sk x) ω₀ k.1
              (fun i hi => Function.update_of_ne (Fin.ne_of_lt hi) _ _)
            unfold stepProb; simp only [sk, hpg, hgood, hact.1, hact.2.2, and_self, ↓reduceIte, Function.update_self, G_k]
          simp_rw [hsp]
          rw [Fintype.sum_option, zero_smul, zero_add]
          let P_k := edgeMarginalMat G_k
          have hterm : ∀ M : PerfectMatching A,
              (if ∀ u : Fin N, G_k.Adj u (M.mate u) then (graphPmCount G_k : ℝ)⁻¹ else 0) • F2_k (some M) =
              if ∀ u : Fin N, G_k.Adj u (M.mate u) then
                v_f k • ((graphPmCount G_k : ℝ)⁻¹ • (1 - pmAdjMat M * P_k - P_k * pmAdjMat M + P_k ^ 2))
              else 0 := fun M => by
            dsimp [F2_k, v_f, P_k]; simp only [hact, ↓reduceIte]
            split_ifs
            · rw [smul_pow, neg_sq, _root_.one_div_pow, smul_smul, smul_smul, mul_comm]
              congr 2
              rw [sq, sub_mul, mul_sub, mul_sub, ← sq (pmAdjMat M), pmAdjMat_sq_eq_one M, ← sq P_k]
              noncomm_ring
            · simp
          simp_rw [hterm, ← Finset.sum_filter, ← Finset.smul_sum]
          -- Sum over M ∈ filt equals (graphPmCount G_k) • (1 - P_k^2)!
          have hcard_filt : (Finset.univ.filter (fun M : PerfectMatching A => ∀ u : Fin N, G_k.Adj u (M.mate u))).card =
              graphPmCount G_k := by
            unfold graphPmCount; symm
            refine Finset.card_bij (fun (M : PerfectMatching G_k) _ =>
              { mate := M.mate, involutive := M.involutive,
                adj := fun u => peelGraph_le_init A ω₀ k.1 u (M.mate u) (M.adj u) }) ?_ ?_ ?_
            · intro M _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.adj⟩
            · intro M₁ _ M₂ _ hEq
              exact PerfectMatching.ext (congrArg (fun M : PerfectMatching A => M.mate) hEq)
            · intro M hM
              exact ⟨{ mate := M.mate, involutive := M.involutive, adj := (Finset.mem_filter.mp hM).2 },
                Finset.mem_univ _, by ext u; rfl⟩
          have havg := edgeMarginalMat_eq_avg_pmAdjMat G_k (peelGraph_le_init A ω₀ k.1)
          have hsum_eval : ((graphPmCount G_k : ℝ)⁻¹) •
              ∑ M ∈ Finset.univ.filter (fun M : PerfectMatching A => ∀ u : Fin N, G_k.Adj u (M.mate u)),
                (1 - pmAdjMat M * P_k - P_k * pmAdjMat M + P_k ^ 2) = 1 - P_k ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              ← Finset.sum_mul, ← Finset.mul_sum, hcard_filt]
            rw [smul_add, smul_sub, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← havg,
              ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
              inv_mul_cancel₀ (by exact_mod_cast hact.2.2.ne'), one_smul, ← sq P_k]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, one_smul]; ring
          rw [hsum_eval, ← smul_sub, sub_sub_cancel]
          have hP2_psd : (P_k ^ 2).PosSemidef := by
            have hH : P_k.IsHermitian := by
              rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact edgeMarginalMat_symm G_k
            have h1 : P_k ^ 2 = P_kᴴ * P_k := by rw [sq, hH.eq]
            rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self P_k
          exact hP2_psd.smul (hv_nn k)
        · have h0 : ∑ x : Option (PerfectMatching A),
              stepProb H A (Function.update ω₀ sk x) sk • F2_k x = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [F2_k, hact]
          rw [h0, sub_zero]
          exact Matrix.PosSemidef.one.smul (hv_nn k)
      · have hemp : fib = ∅ := by
          ext ω; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h1; exact hex ⟨ω, h1⟩
        simp [hemp, Matrix.PosSemidef.zero]
    let u_f : ℝ := 28 * Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ))
    have hu_pos : 0 < u_f := by positivity
    have hfreed := tropp_matrix_freedman_scalar_var (peelWeight H A) (peelWeight_nonneg H A)
      (peelWeight_sum_eq_one H A) (fun j => Fin j.1 → Option (PerfectMatching A)) hist_r Xr
      hXr_herm hXr_adapt hXr_mean hR_pos hXr_bd v_f hv_nn hXr_var hu_pos
    -- Bound σ_sq = ∑ j, 1 / (H - j - 1)^2 ≤ 8 / t_tgt!
    have hσ_le : (∑ j : Fin r_idx, v_f j) ≤ 8 / (t_tgt : ℝ) := by
      have htele_sq : ∑ j : Fin r_idx, v_f j ≤ 4 / (t_tgt : ℝ) := by
        -- Compare with sum_inv_sq_Icc_le on [t_tgt - 1 + 1, H - 1] = [t_tgt, H - 1]!
        have h1 := sum_inv_sq_Icc_le (D := t_tgt - 1) (H := H - 1)
          (by dsimp [t_tgt]; omega) (by dsimp [t_tgt]; omega)
        have hbij : ∑ j : Fin r_idx, v_f j = ∑ r ∈ Finset.Icc ((t_tgt - 1) + 1) (H - 1), (1 : ℝ) / (r : ℝ) ^ 2 := by
          refine Finset.sum_bij (fun (j : Fin r_idx) _ => (H - j.1) - 1) ?_ ?_ ?_ ?_
          · intro j _; rw [Finset.mem_Icc]; dsimp [t_tgt]; omega
          · intro j₁ _ j₂ _ hEq; exact Fin.ext (by dsimp [K] at hr_le; omega)
          · intro r hr; rw [Finset.mem_Icc] at hr
            refine ⟨⟨H - 1 - r, by dsimp [t_tgt] at hr; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
          · intro j _; rfl
        rw [hbij]
        have hle : (2 : ℝ) / ((t_tgt - 1 : ℕ) : ℝ) ≤ 4 / (t_tgt : ℝ) := by
          have ht1 : (0 : ℝ) < ((t_tgt - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ ht1 ht_tgt_pos,
            show ((t_tgt - 1 : ℕ) : ℝ) = (t_tgt : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring]
          have : (100 : ℝ) ≤ (t_tgt : ℝ) := by exact_mod_cast (show 100 ≤ t_tgt by omega)
          linarith
        linarith
      linarith [show (8 : ℝ) / (t_tgt : ℝ) - 4 / (t_tgt : ℝ) = 4 / (t_tgt : ℝ) by ring,
        show (0 : ℝ) ≤ 4 / (t_tgt : ℝ) by positivity]
    -- Check Freedman exponent ≥ 40 * log N!
    have hexp_ge : 40 * Real.log (N : ℝ) ≤ (u_f ^ 2 / 2) / ((∑ j : Fin r_idx, v_f j) + R_f * u_f / 3) := by
      have hden_pos : 0 < (∑ j : Fin r_idx, v_f j) + R_f * u_f / 3 := by
        have hsum_nn : 0 ≤ ∑ j : Fin r_idx, v_f j := Finset.sum_nonneg fun j _ => hv_nn j
        positivity
      have hRu : R_f * u_f / 3 ≤ 1 / (t_tgt : ℝ) := by
        dsimp [R_f, u_f]
        have hsq : Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ)) ≤ 1 / 300 := by
          have hmono : Real.log (N : ℝ) / (t_tgt : ℝ) ≤ Real.log (N : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) (by exact_mod_cast ht_tgt_ge_D)
          exact (Real.sqrt_le_sqrt hmono).trans hsqrt_logN_D
        have h1 : (4 / (t_tgt : ℝ)) * (28 * Real.sqrt (Real.log (N : ℝ) / (t_tgt : ℝ))) / 3 ≤
            (4 / (t_tgt : ℝ)) * (28 * (1 / 300 : ℝ)) / 3 := by gcongr
        linarith [show (4 / (t_tgt : ℝ)) * (28 * (1 / 300 : ℝ)) / 3 = (28 / 225 : ℝ) * (1 / (t_tgt : ℝ)) by ring,
          show (0 : ℝ) ≤ 1 / (t_tgt : ℝ) by positivity]
      have hden_le : (∑ j : Fin r_idx, v_f j) + R_f * u_f / 3 ≤ 9 / (t_tgt : ℝ) := by
        linarith [show (8 : ℝ) / (t_tgt : ℝ) + 1 / (t_tgt : ℝ) = 9 / (t_tgt : ℝ) by ring]
      have hu2 : u_f ^ 2 / 2 = 392 * Real.log (N : ℝ) / (t_tgt : ℝ) := by
        dsimp [u_f]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hu2, le_div_iff₀ hden_pos]
      calc 40 * Real.log (N : ℝ) * ((∑ j : Fin r_idx, v_f j) + R_f * u_f / 3)
          ≤ 40 * Real.log (N : ℝ) * (9 / (t_tgt : ℝ)) := by gcongr
        _ = 360 * Real.log (N : ℝ) / (t_tgt : ℝ) := by ring
        _ ≤ 392 * Real.log (N : ℝ) / (t_tgt : ℝ) := by gcongr; norm_num
    -- Compare failure event with Freedman event!
    have hsum_mono : ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K =>
          IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx), peelWeight H A ω ≤
        ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => u_f ≤ matOpNorm (∑ j : Fin r_idx, Xr j ω)),
          peelWeight H A ω := by
      have hpos_only : ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K =>
            IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx), peelWeight H A ω =
          ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K =>
            IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx)).filter (fun ω => 0 < peelWeight H A ω),
            peelWeight H A ω := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω => 0 < peelWeight H A ω)]
        have h0 : ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K =>
              IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx)).filter (fun ω => ¬ 0 < peelWeight H A ω),
              peelWeight H A ω = 0 :=
          Finset.sum_eq_zero fun ω hω => le_antisymm (not_lt.mp (Finset.mem_filter.mp hω).2) (peelWeight_nonneg H A ω)
        rw [h0, add_zero]
      rw [hpos_only]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => peelWeight_nonneg H A ω)
      intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hω.1).2
      exact ⟨Finset.mem_univ _, hfail_sub ω hω.2 h1 h2⟩
    exact hsum_mono.trans (hfreed.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [neg_div]; linarith [hexp_ge])) (by positivity)))
  exact hfail_step

set_option maxHeartbeats 1600000 in
private lemma peel_step2_cubic_bound
    {N H D : ℕ} (A : SimpleGraph (Fin N)) [DecidableRel A.Adj]
    {C_marg C_p34 C_3 : ℝ}
    (hCmarg_pos : 0 < C_marg) (hC3 : 0 < C_3)
    (hN_100 : 100 ≤ N) (hD_ge100 : (100 : ℝ) ≤ (D : ℝ))
    (hD_ge100_nat : 100 ≤ D) (hD_lt_H : D + 4 ≤ H)
    (hD_ge_6Cmarg : 6 * C_marg ≤ (D : ℝ))
    (hA_tri : Matrix.trace (graphAdjMat A ^ 3) ≤ 4 * C_3 * ((N : ℝ) * (H : ℝ) + (H : ℝ) ^ 3))
    (hdeg_active : ∀ (ω : PeelOmega A (H - D)) (s : ℕ), s ≤ H - D →
      0 < peelWeight H A ω → IsGoodUpTo H A ω s →
      (∀ j ≤ s, ∀ v : Fin N, (peelGraph A ω j).degree v = H - j))
    (hgood0 : ∀ ω : PeelOmega A (H - D), IsGoodUpTo H A ω 0)
    (hgood_props : ∀ (ω : PeelOmega A (H - D)) (s : Fin (H - D)),
      (∀ v : Fin N, (peelGraph A ω s.1).degree v = H - s.1) →
      IsGoodUpTo H A ω s.1 →
      0 < graphPmCount (peelGraph A ω s.1) ∧
      matOpNorm (edgeMarginalMat (peelGraph A ω s.1) -
          (1 / ((H - s.1 : ℕ) : ℝ)) • graphAdjMat (peelGraph A ω s.1)) ≤
        C_marg / ((H - s.1 : ℕ) : ℝ) ∧
      (∀ x y : Fin N, (peelGraph A ω s.1).Adj x y →
        |edgeMarginal (peelGraph A ω s.1) x y - 1 / ((H - s.1 : ℕ) : ℝ)| ≤
          C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2) ∧
      |Real.log (graphPmCount (peelGraph A ω s.1) : ℝ) -
        ((N : ℝ) * (gRate (H - s.1) - gRate (H - s.1 - 1)) -
          (1 / 6 : ℝ) * Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3))| ≤
        C_p34 * (1 + (N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2 +
          Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 4))) :
    ∀ s : Fin (H - D),
      (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A (H - D) =>
          IsGoodUpTo H A ω (H - D) ∧ 0 < peelWeight H A ω),
        peelWeight H A ω *
          |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3)|) ≤
      32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2) := by
  classical
  let K : ℕ := H - D
  have hNR_ge100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_100
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  let goodSet : Finset (PeelOmega A K) :=
    Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω K ∧ 0 < peelWeight H A ω)
  -- #### Step 2: Triangle Survival Recursion (`paper.tex` lines 845–864)
  have htri_step : ∀ s : Fin K,
      (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω (s.1 + 1)),
        peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3)) ≤
      (1 - 3 / ((H - s.1 : ℕ) : ℝ) + 3 * C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2) *
      (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1),
        peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3)) := by
    intro s
    -- Step 2a: Drop indicator 1_{good(s+1)} ≤ 1_{good(s)} on nonnegative tr(C_{s+1}^3)!
    have htr3_nn : ∀ G : SimpleGraph (Fin N), 0 ≤ Matrix.trace (graphAdjMat G ^ 3) := fun G => by
      have hnn : ∀ a b : Fin N, 0 ≤ graphAdjMat G a b := fun a b => by simp [graphAdjMat]; split_ifs <;> norm_num
      have hpow : ∀ p a b, 0 ≤ (graphAdjMat G ^ p) a b := fun p => by
        induction p with
        | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
        | succ p ih => intro a b; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hnn c b)
      rw [Matrix.trace]; exact Finset.sum_nonneg fun a _ => hpow 3 a a
    have hdrop : (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω (s.1 + 1)),
          peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3)) ≤
        (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1 ∧ 0 < peelWeight H A ω),
          peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3)) := by
      have hpos : (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω (s.1 + 1)),
            peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3)) =
          ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω (s.1 + 1))).filter
            (fun ω => 0 < peelWeight H A ω),
            peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3) := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω => 0 < peelWeight H A ω)]
        have h0 : ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω (s.1 + 1))).filter
              (fun ω => ¬ 0 < peelWeight H A ω),
              peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3) = 0 :=
          Finset.sum_eq_zero fun ω hω => by
            have := le_antisymm (not_lt.mp (Finset.mem_filter.mp hω).2) (peelWeight_nonneg H A ω)
            rw [this, zero_mul]
        rw [h0, add_zero]
      rw [hpos]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => mul_nonneg (peelWeight_nonneg H A ω) (htr3_nn _))
      intro ω hω; rw [Finset.mem_filter] at hω ⊢
      exact ⟨Finset.mem_univ _, isGoodUpTo_mono (Nat.le_succ _) (Finset.mem_filter.mp hω.1).2, hω.2⟩
    -- Step 2b: Partition by prefix h = peelHist s.1 ω and evaluate conditional expectation of tr(C_{s+1}^3)!
    have hmaps : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1),
        peelHist s.1 s.2.le ω ∈ (Finset.univ : Finset (Fin s.1 → Option (PerfectMatching A))) := fun _ _ => Finset.mem_univ _
    have hRHS_grp : (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1),
          peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3)) =
        ∑ h : Fin s.1 → Option (PerfectMatching A),
          ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1)).filter
            (fun ω => peelHist s.1 s.2.le ω = h),
            peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    have hLHS_grp : (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1 ∧ 0 < peelWeight H A ω),
          peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3)) ≤
        ∑ h : Fin s.1 → Option (PerfectMatching A),
          ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1)).filter
            (fun ω => peelHist s.1 s.2.le ω = h),
            peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3) := by
      rw [Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => mul_nonneg (peelWeight_nonneg H A ω) (htr3_nn _))
      intro ω hω; rw [Finset.mem_filter] at hω ⊢; exact ⟨Finset.mem_univ _, hω.2.1⟩
    refine hdrop.trans (hLHS_grp.trans ?_)
    rw [hRHS_grp, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    -- If this fiber has NO positive-weight good trajectory, LHS = 0 ≤ RHS!
    by_cases hex : ∃ ω₀ : PeelOmega A K, peelHist s.1 s.2.le ω₀ = h ∧ IsGoodUpTo H A ω₀ s.1 ∧ 0 < peelWeight H A ω₀
    · obtain ⟨ω₀, hω₀, hgood₀, hpw₀⟩ := hex
      have hreg₀ : ∀ v : Fin N, (peelGraph A ω₀ s.1).degree v = H - s.1 :=
        hdeg_active ω₀ s.1 s.2.le hpw₀ hgood₀ s.1 le_rfl
      have ⟨hpm₀, _, hpt_marg, _⟩ := hgood_props ω₀ s hreg₀ hgood₀
      let G_s := peelGraph A ω₀ s.1
      -- On this fiber, IsGoodUpTo s.1 holds for EVERY ω with peelHist s.1 ω = h!
      have hfib_eq : (Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1)).filter
            (fun ω => peelHist s.1 s.2.le ω = h) =
          Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h) := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hh
        have hpref : ∀ i : Fin K, i.1 < s.1 → ω i = ω₀ i := fun i hi =>
          (congrFun hh ⟨i.1, hi⟩).trans (congrFun hω₀ ⟨i.1, hi⟩).symm
        exact (isGoodUpTo_congr_prefix H A ω ω₀ s.1 hpref).mpr hgood₀
      rw [hfib_eq]
      let F_tri : Option (PerfectMatching A) → ℝ := fun x =>
        match x with
        | none => Matrix.trace (graphAdjMat G_s ^ 3)
        | some M => Matrix.trace (graphAdjMat (removeMatching G_s M) ^ 3)
      have hLHS_rew : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h),
          peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3) =
          peelWeight H A ω • F_tri (ω s) := fun ω hω => by
        have hh := (Finset.mem_filter.mp hω).2
        have hpg := peelGraph_congr_prefix A ω ω₀ s.1 (fun i hi =>
          (congrFun hh ⟨i.1, hi⟩).trans (congrFun hω₀ ⟨i.1, hi⟩).symm)
        dsimp only [F_tri, G_s]; rw [smul_eq_mul]
        have hpg1 : peelGraph A ω (s.1 + 1) =
            match ω s with | none => G_s | some M => removeMatching G_s M := by
          conv_lhs => unfold peelGraph
          simp only [s.2, ↓reduceDIte, Fin.eta, hpg, G_s]
        rw [hpg1]; cases ω s <;> rfl
      have hRHS_rew : ∀ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h),
          peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) =
          peelWeight H A ω * Matrix.trace (graphAdjMat G_s ^ 3) := fun ω hω => by
        have hh := (Finset.mem_filter.mp hω).2
        have hpg := peelGraph_congr_prefix A ω ω₀ s.1 (fun i hi =>
          (congrFun hh ⟨i.1, hi⟩).trans (congrFun hω₀ ⟨i.1, hi⟩).symm)
        rw [hpg]
      rw [Finset.sum_congr rfl hLHS_rew, peelWeight_fiber_sum H A s h ω₀ hω₀ F_tri,
        Finset.sum_congr rfl hRHS_rew, ← Finset.sum_mul, smul_eq_mul]
      rw [show (1 - 3 / ((H - s.1 : ℕ) : ℝ) + 3 * C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2) *
          ((∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h), peelWeight H A ω) *
            Matrix.trace (graphAdjMat G_s ^ 3)) =
          (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => peelHist s.1 s.2.le ω = h), peelWeight H A ω) *
            ((1 - 3 / ((H - s.1 : ℕ) : ℝ) + 3 * C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2) *
              Matrix.trace (graphAdjMat G_s ^ 3)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun ω _ => peelWeight_nonneg H A ω)
      -- Evaluate E_{M ~ G_s}[tr((G_s \ M)^3)]!
      -- For EVERY directed triangle (a, b, c) of G_s: a, b, c are pairwise distinct and pairwise adjacent!
      -- So the 3 edges ab, bc, ca are pairwise adjacent, hence AT MOST ONE lies in M!
      -- Thus 1_{(a,b,c) ⊆ G_s \ M} = 1 - 1_{M a = b} - 1_{M b = c} - 1_{M c = a}!
      have hsp : ∀ x : Option (PerfectMatching A),
          stepProb H A (Function.update ω₀ s x) s =
          match x with
          | none => 0
          | some M => if ∀ u : Fin N, G_s.Adj u (M.mate u) then (graphPmCount G_s : ℝ)⁻¹ else 0 := fun x => by
        have hpg := peelGraph_congr_prefix A (Function.update ω₀ s x) ω₀ s.1
          (fun i hi => Function.update_of_ne (Fin.ne_of_lt hi) _ _)
        have hgood := isGoodUpTo_congr_prefix H A (Function.update ω₀ s x) ω₀ s.1
          (fun i hi => Function.update_of_ne (Fin.ne_of_lt hi) _ _)
        unfold stepProb; simp only [hpg, hgood, hgood₀, hpm₀, and_self, ↓reduceIte, Function.update_self, G_s]
      simp_rw [hsp, smul_eq_mul]
      rw [Fintype.sum_option, zero_mul, zero_add]
      have htr3_expand : ∀ G : SimpleGraph (Fin N),
          Matrix.trace (graphAdjMat G ^ 3) =
            ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
              if G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then (1 : ℝ) else 0 := fun G => by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.diag_apply, pow_succ, sq, Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        simp only [graphAdjMat, Matrix.of_apply]
        by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;> by_cases h3 : G.Adj c a <;>
          simp [h1, h2, h3]
      have hterm_M : ∀ M : PerfectMatching A,
          (if ∀ u : Fin N, G_s.Adj u (M.mate u) then (graphPmCount G_s : ℝ)⁻¹ else 0) * F_tri (some M) =
          if ∀ u : Fin N, G_s.Adj u (M.mate u) then
            (graphPmCount G_s : ℝ)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
              if G_s.Adj a b ∧ G_s.Adj b c ∧ G_s.Adj c a then
                (1 - (if M.mate a = b then (1 : ℝ) else 0) - (if M.mate b = c then (1 : ℝ) else 0) -
                  (if M.mate c = a then (1 : ℝ) else 0))
              else 0
          else 0 := fun M => by
        dsimp [F_tri]
        split_ifs
        · congr 1; rw [htr3_expand]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          by_cases htri : G_s.Adj a b ∧ G_s.Adj b c ∧ G_s.Adj c a
          · have hab : a ≠ b := G_s.ne_of_adj htri.1
            have hbc : b ≠ c := G_s.ne_of_adj htri.2.1
            have hca : c ≠ a := G_s.ne_of_adj htri.2.2
            -- At most one of M.mate a = b, M.mate b = c, M.mate c = a can hold (since M.mate is an involution)!
            by_cases h1 : M.mate a = b
            · have h2 : M.mate b ≠ c := fun h => hca.symm (by rw [← h, ← h1, M.involutive])
              have h3 : M.mate c ≠ a := fun h => hbc (by rw [← h1, ← h, M.involutive])
              simp [removeMatching, htri, h1, h2, h3]
            · by_cases h2 : M.mate b = c
              · have h3 : M.mate c ≠ a := fun h => hab (by rw [← h, ← h2, M.involutive])
                simp [removeMatching, htri, h1, h2, h3]
              · by_cases h3 : M.mate c = a
                · simp [removeMatching, htri, h1, h2, h3]
                · simp [removeMatching, htri, h1, h2, h3]
          · have hnot : ¬ ((removeMatching G_s M).Adj a b ∧ (removeMatching G_s M).Adj b c ∧ (removeMatching G_s M).Adj c a) :=
              fun ⟨h1, h2, h3⟩ => htri ⟨h1.1, h2.1, h3.1⟩
            simp [htri, hnot]
        · simp
      simp_rw [hterm_M]; rw [← Finset.sum_filter, ← Finset.mul_sum]
      -- Swap sum over M and triple sum over (a, b, c)!
      have hswap : ∑ M ∈ Finset.univ.filter (fun M : PerfectMatching A => ∀ u : Fin N, G_s.Adj u (M.mate u)),
          ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            (if G_s.Adj a b ∧ G_s.Adj b c ∧ G_s.Adj c a then
              1 - (if M.mate a = b then (1 : ℝ) else 0) - (if M.mate b = c then (1 : ℝ) else 0) -
                (if M.mate c = a then (1 : ℝ) else 0)
            else 0) =
          ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            ∑ M ∈ Finset.univ.filter (fun M : PerfectMatching A => ∀ u : Fin N, G_s.Adj u (M.mate u)),
              (if G_s.Adj a b ∧ G_s.Adj b c ∧ G_s.Adj c a then
                1 - (if M.mate a = b then (1 : ℝ) else 0) - (if M.mate b = c then (1 : ℝ) else 0) -
                  (if M.mate c = a then (1 : ℝ) else 0)
              else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      rw [htr3_expand G_s, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases htri : G_s.Adj a b ∧ G_s.Adj b c ∧ G_s.Adj c a
      · simp only [htri, and_self, ↓reduceIte, mul_one]
        -- Average of (1 - 1_{ab} - 1_{bc} - 1_{ca}) over M ∈ filt equals 1 - P_{ab} - P_{bc} - P_{ca}!
        have havg_entry : ∀ u v : Fin N,
            (graphPmCount G_s : ℝ)⁻¹ *
              (∑ M ∈ Finset.univ.filter (fun M : PerfectMatching A => ∀ w : Fin N, G_s.Adj w (M.mate w)),
                if M.mate u = v then (1 : ℝ) else 0) = edgeMarginal G_s u v := fun u v => by
          have h1 := congrFun (congrFun (edgeMarginalMat_eq_avg_pmAdjMat G_s (peelGraph_le_init A ω₀ s.1)) u) v
          simpa [edgeMarginalMat, pmAdjMat] using h1.symm
        have hcard_filt : (Finset.univ.filter (fun M : PerfectMatching A => ∀ u : Fin N, G_s.Adj u (M.mate u))).card =
            graphPmCount G_s := by
          unfold graphPmCount; symm
          refine Finset.card_bij (fun (M : PerfectMatching G_s) _ =>
            { mate := M.mate, involutive := M.involutive,
              adj := fun u => peelGraph_le_init A ω₀ s.1 u (M.mate u) (M.adj u) }) ?_ ?_ ?_
          · intro M _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.adj⟩
          · intro M₁ _ M₂ _ hEq
            exact PerfectMatching.ext (congrArg (fun M : PerfectMatching A => M.mate) hEq)
          · intro M hM
            exact ⟨{ mate := M.mate, involutive := M.involutive, adj := (Finset.mem_filter.mp hM).2 },
              Finset.mem_univ _, by ext u; rfl⟩
        have heval : (graphPmCount G_s : ℝ)⁻¹ *
            ∑ M ∈ Finset.univ.filter (fun M : PerfectMatching A => ∀ u : Fin N, G_s.Adj u (M.mate u)),
              (1 - (if M.mate a = b then (1 : ℝ) else 0) - (if M.mate b = c then (1 : ℝ) else 0) -
                (if M.mate c = a then (1 : ℝ) else 0)) =
            1 - edgeMarginal G_s a b - edgeMarginal G_s b c - edgeMarginal G_s c a := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_filt,
            mul_sub, inv_mul_cancel₀ (show (graphPmCount G_s : ℝ) ≠ 0 by exact_mod_cast hpm₀.ne'), havg_entry]
        rw [heval]
        have h1 := (abs_le.mp (hpt_marg a b htri.1)).1
        have h2 := (abs_le.mp (hpt_marg b c htri.2.1)).1
        have h3 := (abs_le.mp (hpt_marg c a htri.2.2)).1
        linarith [show (3 : ℝ) / ((H - s.1 : ℕ) : ℝ) =
            1 / ((H - s.1 : ℕ) : ℝ) + 1 / ((H - s.1 : ℕ) : ℝ) + 1 / ((H - s.1 : ℕ) : ℝ) by ring,
          show 3 * C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2 =
            C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2 + C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2 +
            C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2 by ring]
      · simp [htri]
    · -- No positive-weight good trajectory in fiber h: LHS = 0 ≤ RHS!
      have hLHS0 : ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1)).filter
            (fun ω => peelHist s.1 s.2.le ω = h),
            peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω (s.1 + 1)) ^ 3) = 0 := by
        refine Finset.sum_eq_zero fun ω hω => ?_
        have h1 := (Finset.mem_filter.mp hω).1
        have h2 := (Finset.mem_filter.mp hω).2
        have hnot_pos : ¬ 0 < peelWeight H A ω := fun hp => hex ⟨ω, h2, (Finset.mem_filter.mp h1).2, hp⟩
        rw [le_antisymm (not_lt.mp hnot_pos) (peelWeight_nonneg H A ω), zero_mul]
      rw [hLHS0]
      have hfac_nn : 0 ≤ 1 - 3 / ((H - s.1 : ℕ) : ℝ) + 3 * C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2 := by
        have ht100 : (100 : ℝ) ≤ ((H - s.1 : ℕ) : ℝ) := by
          have : D ≤ H - s.1 := by dsimp [K] at s; omega
          exact hD_ge100.trans (by exact_mod_cast this)
        have h3 : 3 / ((H - s.1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith [show 0 ≤ 3 * C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2 by positivity]
      exact mul_nonneg hfac_nn (Finset.sum_nonneg fun ω _ => mul_nonneg (peelWeight_nonneg H A ω) (htr3_nn _))
  -- Iterate htri_step from 0 to s: E[tr(C_s^3) 1_{good(s)}] ≤ exp(2) * ((H - s) / H)^3 * tr(A^3)!
  have htri_iter : ∀ (s : ℕ) (hs : s ≤ K),
      (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s),
        peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s) ^ 3)) ≤
      Real.exp (3 * C_marg * (1 / ((H - s : ℕ) : ℝ) - 1 / (H : ℝ)) * 2) *
        (((H - s : ℕ) : ℝ) / (H : ℝ)) ^ 3 * Matrix.trace (graphAdjMat A ^ 3) := by
    intro s
    induction s with
    | zero =>
      intro _
      have hfilt : Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω 0) = Finset.univ := by
        ext ω; simp [hgood0 ω]
      have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hfilt, Nat.sub_zero, sub_self, mul_zero, zero_mul, Real.exp_zero, div_self hH_pos.ne',
        one_pow, mul_one, one_mul]
      simp only [peelGraph, ← Finset.sum_mul, peelWeight_sum_eq_one, one_mul, le_refl]
    | succ s ihs =>
      intro hs
      have hstep := htri_step ⟨s, hs⟩
      have ih := ihs (by omega)
      -- Compare factor (1 - 3/t + 3 C_marg / t^2) with exp(6 C_marg (1/(t-1) - 1/t)) * ((t-1)/t)^3!
      let t : ℕ := H - s
      have ht_ge100 : (100 : ℝ) ≤ (t : ℝ) := by
        have : D ≤ t := by dsimp [t, K] at hs ⊢; omega
        exact hD_ge100.trans (by exact_mod_cast this)
      have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
      have ht1_eq : H - (s + 1) = t - 1 := by dsimp [t]; omega
      have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by rw [ht1_cast]; linarith
      have hfac_le : 1 - 3 / (t : ℝ) + 3 * C_marg / (t : ℝ) ^ 2 ≤
          Real.exp (6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ))) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 := by
        -- Note ((t-1)/t)^3 = 1 - 3/t + 3/t^2 - 1/t^3 ≥ 1 - 3/t (for t ≥ 100), and ((t-1)/t)^3 ≥ 1/2!
        have hcub : 1 - 3 / (t : ℝ) ≤ (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 := by
          rw [ht1_cast]
          have hid : ((t : ℝ) - 1) ^ 3 / (t : ℝ) ^ 3 - (1 - 3 / (t : ℝ)) =
              (3 * (t : ℝ) - 1) / (t : ℝ) ^ 3 := by field_simp [ht_pos.ne']; ring
          rw [div_pow]; have : 0 ≤ (3 * (t : ℝ) - 1) / (t : ℝ) ^ 3 := div_nonneg (by linarith) (by positivity)
          linarith
        have hcub_half : (1 / 2 : ℝ) ≤ (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 := by
          have : 3 / (t : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ ht_pos]; linarith
          linarith
        have hexp_lo : 1 + 6 * C_marg / (t : ℝ) ^ 2 ≤ Real.exp (6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ))) := by
          have h1 := Real.add_one_le_exp (6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ)))
          have h2 : 1 / (t : ℝ) ^ 2 ≤ 1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ) := by
            rw [show 1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ) = 1 / (((t - 1 : ℕ) : ℝ) * (t : ℝ)) by
              rw [ht1_cast]; field_simp [ht_pos.ne', show (t : ℝ) - 1 ≠ 0 by linarith]; ring]
            exact one_div_le_one_div_of_le (mul_pos ht1_pos ht_pos) (by rw [ht1_cast]; nlinarith)
          have hmul : 6 * C_marg * (1 / (t : ℝ) ^ 2) ≤ 6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
          linarith [show 6 * C_marg * (1 / (t : ℝ) ^ 2) = 6 * C_marg / (t : ℝ) ^ 2 by ring]
        calc 1 - 3 / (t : ℝ) + 3 * C_marg / (t : ℝ) ^ 2
            ≤ (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 + (6 * C_marg / (t : ℝ) ^ 2) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 := by
              have hterm : 3 * C_marg / (t : ℝ) ^ 2 ≤
                  (6 * C_marg / (t : ℝ) ^ 2) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 := by
                nlinarith [show 6 * C_marg / (t : ℝ) ^ 2 = 2 * (3 * C_marg / (t : ℝ) ^ 2) by ring,
                  show 0 ≤ 3 * C_marg / (t : ℝ) ^ 2 by positivity]
              linarith
          _ = (1 + 6 * C_marg / (t : ℝ) ^ 2) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 := by ring
          _ ≤ Real.exp (6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ))) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_right hexp_lo (by positivity)
      have hfac_nn : 0 ≤ 1 - 3 / (t : ℝ) + 3 * C_marg / (t : ℝ) ^ 2 := by
        have : 3 / (t : ℝ) ≤ 1 := by rw [div_le_one ht_pos]; linarith
        linarith [show 0 ≤ 3 * C_marg / (t : ℝ) ^ 2 by positivity]
      have hRHS_nn : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s),
          peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s) ^ 3) := by
        refine Finset.sum_nonneg fun ω _ => mul_nonneg (peelWeight_nonneg H A ω) ?_
        have hnn : ∀ a b : Fin N, 0 ≤ graphAdjMat (peelGraph A ω s) a b := fun a b => by
          simp [graphAdjMat]; split_ifs <;> norm_num
        have hpow : ∀ p a b, 0 ≤ (graphAdjMat (peelGraph A ω s) ^ p) a b := fun p => by
          induction p with
          | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
          | succ p ih => intro a b; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hnn c b)
        rw [Matrix.trace]; exact Finset.sum_nonneg fun a _ => hpow 3 a a
      calc _ ≤ (1 - 3 / (t : ℝ) + 3 * C_marg / (t : ℝ) ^ 2) *
              (Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) * ((t : ℝ) / (H : ℝ)) ^ 3 *
                Matrix.trace (graphAdjMat A ^ 3)) :=
            hstep.trans (mul_le_mul_of_nonneg_left ih hfac_nn)
        _ ≤ (Real.exp (6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ))) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3) *
              (Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) * ((t : ℝ) / (H : ℝ)) ^ 3 *
                Matrix.trace (graphAdjMat A ^ 3)) := by
            refine mul_le_mul_of_nonneg_right hfac_le ?_
            have hA3_nn : 0 ≤ Matrix.trace (graphAdjMat A ^ 3) := by
              have hnn : ∀ a b : Fin N, 0 ≤ graphAdjMat A a b := fun a b => by simp [graphAdjMat]; split_ifs <;> norm_num
              have hpow : ∀ p a b, 0 ≤ (graphAdjMat A ^ p) a b := fun p => by
                induction p with
                | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
                | succ p ih => intro a b; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hnn c b)
              rw [Matrix.trace]; exact Finset.sum_nonneg fun a _ => hpow 3 a a
            positivity
        _ = Real.exp (3 * C_marg * (1 / ((H - (s + 1) : ℕ) : ℝ) - 1 / (H : ℝ)) * 2) *
              (((H - (s + 1) : ℕ) : ℝ) / (H : ℝ)) ^ 3 * Matrix.trace (graphAdjMat A ^ 3) := by
            rw [ht1_eq]
            have hexp_comb : Real.exp (6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ))) *
                Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) =
                Real.exp (3 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (H : ℝ)) * 2) := by
              rw [← Real.exp_add]; congr 1; ring
            have hcub_comb : (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 * ((t : ℝ) / (H : ℝ)) ^ 3 =
                (((t - 1 : ℕ) : ℝ) / (H : ℝ)) ^ 3 := by
              rw [← mul_pow, div_mul_div_cancel₀ ht_pos.ne']
            calc Real.exp (6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ))) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 *
                  (Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) * ((t : ℝ) / (H : ℝ)) ^ 3 *
                    Matrix.trace (graphAdjMat A ^ 3))
                = (Real.exp (6 * C_marg * (1 / ((t - 1 : ℕ) : ℝ) - 1 / (t : ℝ))) *
                    Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2)) *
                  ((((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ 3 * ((t : ℝ) / (H : ℝ)) ^ 3) *
                    Matrix.trace (graphAdjMat A ^ 3) := by ring
              _ = _ := by rw [hexp_comb, hcub_comb]
  -- Deduce eq:peel-cubic: E[|tr(B_{C_s}^3)| 1_{goodSet}] ≤ 32 + 4 * exp(2) * C_3 * (1 + N / H^2) for every s : Fin K!
  have hpeel_cubic : ∀ s : Fin K,
      (∑ ω ∈ goodSet, peelWeight H A ω *
        |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3)|) ≤
      32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2) := by
    intro s
    let t : ℕ := H - s.1
    have ht_ge_D : D ≤ t := by dsimp [t, K] at s ⊢; omega
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : (D : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_D
      linarith
    have hpt : ∀ ω ∈ goodSet,
        |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) (t : ℝ) ^ 3)| ≤
          32 + (t : ℝ)⁻¹ ^ 3 * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) := by
      intro ω hω
      have ⟨hgood, hpw⟩ := (Finset.mem_filter.mp hω).2
      have hreg_s : ∀ v : Fin N, (peelGraph A ω s.1).degree v = t := hdeg_active ω K le_rfl hpw hgood s.1 s.2.le
      have hB3 := (prop_3_4_trace_B3_B4_bounds (by omega) (peelGraph A ω s.1) ht_pos
        (fun v => by rw [hreg_s v])).1
      have htr_smul : Matrix.trace (((t : ℝ)⁻¹ • graphAdjMat (peelGraph A ω s.1)) ^ 3) =
          (t : ℝ)⁻¹ ^ 3 * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) := by
        rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
      rw [htr_smul] at hB3
      have htri := abs_sub_abs_le_abs_sub (Matrix.trace (centeredAdjMat (peelGraph A ω s.1) (t : ℝ) ^ 3))
        ((((N : ℝ) - 1) / (N : ℝ)) ^ 3 * ((t : ℝ)⁻¹ ^ 3 * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3)))
      have hG3_nn : 0 ≤ Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) := by
        have hnn : ∀ a b : Fin N, 0 ≤ graphAdjMat (peelGraph A ω s.1) a b := fun a b => by
          simp [graphAdjMat]; split_ifs <;> norm_num
        have hpow : ∀ p a b, 0 ≤ (graphAdjMat (peelGraph A ω s.1) ^ p) a b := fun p => by
          induction p with
          | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
          | succ p ih => intro a b; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hnn c b)
        rw [Matrix.trace]; exact Finset.sum_nonneg fun a _ => hpow 3 a a
      have hα_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) hNR_pos.le
      have hα_le1 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := (div_le_one hNR_pos).mpr (by linarith)
      have hα3 : (((N : ℝ) - 1) / (N : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ hα_nn hα_le1
      have habs_rhs : |(((N : ℝ) - 1) / (N : ℝ)) ^ 3 * ((t : ℝ)⁻¹ ^ 3 * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3))| ≤
          (t : ℝ)⁻¹ ^ 3 * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [show 0 ≤ (t : ℝ)⁻¹ ^ 3 * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) by positivity]
      linarith
    have hsum1 : ∑ ω ∈ goodSet, peelWeight H A ω *
          |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) (t : ℝ) ^ 3)| ≤
        32 * (∑ ω ∈ goodSet, peelWeight H A ω) +
          (t : ℝ)⁻¹ ^ 3 * ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1),
            peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) := by
      calc ∑ ω ∈ goodSet, peelWeight H A ω *
              |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) (t : ℝ) ^ 3)|
          ≤ ∑ ω ∈ goodSet, peelWeight H A ω *
              (32 + (t : ℝ)⁻¹ ^ 3 * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3)) :=
            Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hpt ω hω) (peelWeight_nonneg H A ω)
        _ = 32 * (∑ ω ∈ goodSet, peelWeight H A ω) +
              (t : ℝ)⁻¹ ^ 3 * ∑ ω ∈ goodSet,
                peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ 32 * (∑ ω ∈ goodSet, peelWeight H A ω) +
              (t : ℝ)⁻¹ ^ 3 * ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω s.1),
                peelWeight H A ω * Matrix.trace (graphAdjMat (peelGraph A ω s.1) ^ 3) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => mul_nonneg (peelWeight_nonneg H A ω) ?_)
            · intro ω hω; rw [Finset.mem_filter] at hω ⊢
              exact ⟨Finset.mem_univ _, isGoodUpTo_mono s.2.le hω.2.1⟩
            · have hnn : ∀ a b : Fin N, 0 ≤ graphAdjMat (peelGraph A ω s.1) a b := fun a b => by
                simp [graphAdjMat]; split_ifs <;> norm_num
              have hpow : ∀ p a b, 0 ≤ (graphAdjMat (peelGraph A ω s.1) ^ p) a b := fun p => by
                induction p with
                | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
                | succ p ih => intro a b; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hnn c b)
              rw [Matrix.trace]; exact Finset.sum_nonneg fun a _ => hpow 3 a a
    have hgood_le1 : ∑ ω ∈ goodSet, peelWeight H A ω ≤ 1 := by
      rw [← peelWeight_sum_eq_one H A]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => peelWeight_nonneg H A ω)
    have hiter := htri_iter s.1 s.2.le
    have hexp_le2 : Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) ≤ Real.exp 2 := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 / (t : ℝ) - 1 / (H : ℝ) ≤ 1 / (D : ℝ) := by
        have htD : (D : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_D
        have hle := one_div_le_one_div_of_le (by linarith) htD
        have hHnn : 0 ≤ 1 / (H : ℝ) := by positivity
        linarith
      have h2 : 6 * C_marg / (D : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hD_ge_6Cmarg
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * C_marg by linarith)
      linarith [show 3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2 = 6 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) by ring,
        show 6 * C_marg * (1 / (D : ℝ)) = 6 * C_marg / (D : ℝ) by ring]
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbound2 : (t : ℝ)⁻¹ ^ 3 *
        (Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) * ((t : ℝ) / (H : ℝ)) ^ 3 *
          Matrix.trace (graphAdjMat A ^ 3)) ≤
        4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2) := by
      have hcancel : (t : ℝ)⁻¹ ^ 3 * (((t : ℝ) / (H : ℝ)) ^ 3) = ((H : ℝ) ^ 3)⁻¹ := by
        rw [inv_pow, div_pow]; field_simp [ht_pos.ne', hH_pos.ne']
      have hA3_nn : 0 ≤ Matrix.trace (graphAdjMat A ^ 3) := by
        have hnn : ∀ a b : Fin N, 0 ≤ graphAdjMat A a b := fun a b => by simp [graphAdjMat]; split_ifs <;> norm_num
        have hpow : ∀ p a b, 0 ≤ (graphAdjMat A ^ p) a b := fun p => by
          induction p with
          | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
          | succ p ih => intro a b; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hnn c b)
        rw [Matrix.trace]; exact Finset.sum_nonneg fun a _ => hpow 3 a a
      calc (t : ℝ)⁻¹ ^ 3 * (Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) *
              ((t : ℝ) / (H : ℝ)) ^ 3 * Matrix.trace (graphAdjMat A ^ 3))
          = Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) *
              ((t : ℝ)⁻¹ ^ 3 * ((t : ℝ) / (H : ℝ)) ^ 3) * Matrix.trace (graphAdjMat A ^ 3) := by ring
        _ = Real.exp (3 * C_marg * (1 / (t : ℝ) - 1 / (H : ℝ)) * 2) * ((H : ℝ) ^ 3)⁻¹ *
              Matrix.trace (graphAdjMat A ^ 3) := by rw [hcancel]
        _ ≤ Real.exp 2 * ((H : ℝ) ^ 3)⁻¹ * (4 * C_3 * ((N : ℝ) * (H : ℝ) + (H : ℝ) ^ 3)) := by
              gcongr
        _ = 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2) := by
              field_simp [hH_pos.ne']; ring
    have hfin : ∑ ω ∈ goodSet, peelWeight H A ω *
          |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) (t : ℝ) ^ 3)| ≤
        32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2) := by
      have h32 : 32 * (∑ ω ∈ goodSet, peelWeight H A ω) ≤ 32 := by linarith [hgood_le1]
      exact hsum1.trans (add_le_add h32 ((mul_le_mul_of_nonneg_left hiter (by positivity)).trans hbound2))
    exact hfin
  exact hpeel_cubic

set_option maxHeartbeats 1600000 in
private lemma peel_step3_jensen_bound
    {N H D : ℕ} (A : SimpleGraph (Fin N)) [DecidableRel A.Adj]
    {C_marg C_p34 C_3 : ℝ}
    (hCp34_pos : 0 < C_p34) (hC3 : 0 < C_3)
    (hN_100 : 100 ≤ N) (hD_ge100 : (100 : ℝ) ≤ (D : ℝ))
    (hD_ge100_nat : 100 ≤ D) (hD_lt_H : D + 4 ≤ H)
    (hH_le_sqrt : (H : ℝ) ≤ Real.sqrt (N : ℝ))
    (hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ))
    (hdeg_active : ∀ (ω : PeelOmega A (H - D)) (s : ℕ), s ≤ H - D →
      0 < peelWeight H A ω → IsGoodUpTo H A ω s →
      (∀ j ≤ s, ∀ v : Fin N, (peelGraph A ω j).degree v = H - j))
    (hgood_props : ∀ (ω : PeelOmega A (H - D)) (s : Fin (H - D)),
      (∀ v : Fin N, (peelGraph A ω s.1).degree v = H - s.1) →
      IsGoodUpTo H A ω s.1 →
      0 < graphPmCount (peelGraph A ω s.1) ∧
      matOpNorm (edgeMarginalMat (peelGraph A ω s.1) -
          (1 / ((H - s.1 : ℕ) : ℝ)) • graphAdjMat (peelGraph A ω s.1)) ≤
        C_marg / ((H - s.1 : ℕ) : ℝ) ∧
      (∀ x y : Fin N, (peelGraph A ω s.1).Adj x y →
        |edgeMarginal (peelGraph A ω s.1) x y - 1 / ((H - s.1 : ℕ) : ℝ)| ≤
          C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2) ∧
      |Real.log (graphPmCount (peelGraph A ω s.1) : ℝ) -
        ((N : ℝ) * (gRate (H - s.1) - gRate (H - s.1 - 1)) -
          (1 / 6 : ℝ) * Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3))| ≤
        C_p34 * (1 + (N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2 +
          Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 4)))
    (hP_good_ge : (1 / 2 : ℝ) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A (H - D) =>
        IsGoodUpTo H A ω (H - D) ∧ 0 < peelWeight H A ω), peelWeight H A ω)
    (hpeel_cubic : ∀ s : Fin (H - D),
      (∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A (H - D) =>
          IsGoodUpTo H A ω (H - D) ∧ 0 < peelWeight H A ω),
        peelWeight H A ω *
          |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3)|) ≤
      32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) :
    ((N : ℝ) * (gRate H - gRate D) -
      (100 + 20 * C_p34 * 2000 + 200 * C_3 * Real.exp 2) *
        Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ) + (H : ℝ))) ≤
      Real.log (colCount (H - D) A : ℝ) := by
  classical
  let K : ℕ := H - D
  let C_peel : ℝ := 100 + 20 * C_p34 * 2000 + 200 * C_3 * Real.exp 2
  have hNR_ge100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_100
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  let goodSet : Finset (PeelOmega A K) :=
    Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω K ∧ 0 < peelWeight H A ω)
  -- #### Step 3: Pointwise `prop_3_4_direct_trace_reg` + Discrete Jensen (`paper.tex` lines 867–883)
  -- Every ω ∈ goodSet yields a distinct element of `IsDisjointPmTuple A K`, so `goodSet.card ≤ colCount K A`!
  have hgood_extract : ∀ ω ∈ goodSet, ∀ s : Fin K,
      ∃ M : PerfectMatching A, ω s = some M ∧ ∀ u : Fin N, (peelGraph A ω s.1).Adj u (M.mate u) := by
    intro ω hω s
    have ⟨hgood, hpw⟩ := (Finset.mem_filter.mp hω).2
    have hreg_s := hdeg_active ω K le_rfl hpw hgood s.1 s.2.le
    have hgood_s := isGoodUpTo_mono s.2.le hgood
    have hpm_s := (hgood_props ω s hreg_s hgood_s).1
    have hsp_pos : 0 < stepProb H A ω s := by
      by_contra hle; push Not at hle
      have h0 : stepProb H A ω s = 0 := le_antisymm hle (stepProb_nonneg H A ω _)
      have hpw0 : peelWeight H A ω = 0 := Finset.prod_eq_zero (Finset.mem_univ s) h0
      linarith
    unfold stepProb at hsp_pos
    simp only [hgood_s, hpm_s, and_self, ↓reduceIte] at hsp_pos
    rcases hωs : ω s with _ | M
    · rw [hωs] at hsp_pos; linarith
    · rw [hωs] at hsp_pos
      refine ⟨M, rfl, ?_⟩
      by_contra hnot; simp only [hnot, ↓reduceIte] at hsp_pos; linarith
  have hP_pos : 0 < ∑ ω ∈ goodSet, peelWeight H A ω :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hP_good_ge
  have hgood_ne : goodSet.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hP_pos; linarith
  obtain ⟨ω_wit, hω_wit⟩ := hgood_ne
  let M_wit : PerfectMatching A := (hgood_extract ω_wit hω_wit ⟨0, hK_pos⟩).choose
  have hcard_le_col : goodSet.card ≤ colCount K A := by
    unfold colCount
    refine Finset.card_le_card_of_injOn (fun ω => fun s : Fin K =>
      if h : ω ∈ goodSet then (hgood_extract ω h s).choose else M_wit) ?_ ?_
    · intro ω hω
      rw [Finset.mem_coe] at hω
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij x hmate
      simp only [hω, ↓reduceDIte] at hmate
      -- WLOG i < j: edge (x, M_i x) was removed at step i, so cannot lie in peelGraph at step j!
      have hlt_contra : ∀ a b : Fin K, a.1 < b.1 →
          ((hgood_extract ω hω a).choose).mate x = ((hgood_extract ω hω b).choose).mate x → False := by
        intro a b hab hEq
        have ⟨hωa, _⟩ := (hgood_extract ω hω a).choose_spec
        have ⟨_, hMb_adj⟩ := (hgood_extract ω hω b).choose_spec
        -- By induction on step t ≥ a.1 + 1, ¬ (peelGraph A ω t).Adj x (M_a.mate x)!
        have hremoved : ∀ t : ℕ, a.1 + 1 ≤ t →
            ¬ (peelGraph A ω t).Adj x ((hgood_extract ω hω a).choose.mate x) := by
          intro t
          induction t with
          | zero => intro h; omega
          | succ t iht =>
            intro ht
            by_cases hteq : t = a.1
            · subst hteq
              have hpg_a : peelGraph A ω (a.1 + 1) = removeMatching (peelGraph A ω a.1) (hgood_extract ω hω a).choose := by
                have hdef : peelGraph A ω (a.1 + 1) =
                    if h : a.1 < K then
                      match ω ⟨a.1, h⟩ with
                      | none => peelGraph A ω a.1
                      | some M => removeMatching (peelGraph A ω a.1) M
                    else peelGraph A ω a.1 := rfl
                rw [hdef]; split_ifs with hlt
                · have hfin : (⟨a.1, hlt⟩ : Fin K) = a := Fin.ext rfl
                  rw [hfin]
                  have hmatch : ∀ x : Option (PerfectMatching A),
                      x = some (hgood_extract ω hω a).choose →
                      (match x with | none => peelGraph A ω a.1 | some M => removeMatching (peelGraph A ω a.1) M) =
                        removeMatching (peelGraph A ω a.1) (hgood_extract ω hω a).choose := by
                    intro x hx; subst hx; rfl
                  exact hmatch (ω a) hωa
                · exact absurd a.2 hlt
              rw [hpg_a]; intro ⟨_, hne⟩; exact hne rfl
            · have hprev := iht (by omega)
              dsimp [peelGraph]; split_ifs with htK
              · cases ω ⟨t, htK⟩ with
                | none => exact hprev
                | some _ => intro h; exact hprev h.1
              · exact hprev
        exact hremoved b.1 hab (hEq ▸ hMb_adj x)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hlt_contra i j hlt hmate
      · exact hlt_contra j i hgt hmate.symm
    · intro ω₁ hω₁ ω₂ hω₂ hEq
      rw [Finset.mem_coe] at hω₁ hω₂
      funext s
      have h1 := (hgood_extract ω₁ hω₁ s).choose_spec.1
      have h2 := (hgood_extract ω₂ hω₂ s).choose_spec.1
      have hm := congrFun hEq s
      simp only [hω₁, hω₂, ↓reduceDIte] at hm
      rw [h1, h2, hm]
  -- Exact weight formula on goodSet: peelWeight H A ω * exp (∑ s, log(graphPmCount C_s)) = 1!
  let logPmSum : PeelOmega A K → ℝ := fun ω =>
    ∑ s : Fin K, Real.log (graphPmCount (peelGraph A ω s.1) : ℝ)
  have hweight_cancel : ∀ ω ∈ goodSet, peelWeight H A ω * Real.exp (logPmSum ω) = 1 := by
    intro ω hω
    have ⟨hgood, hpw⟩ := (Finset.mem_filter.mp hω).2
    dsimp [peelWeight, logPmSum]
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun s _ => ?_
    have hreg_s := hdeg_active ω K le_rfl hpw hgood s.1 s.2.le
    have hgood_s := isGoodUpTo_mono s.2.le hgood
    have hpm_s := (hgood_props ω s hreg_s hgood_s).1
    obtain ⟨M, hωs, hMadj⟩ := hgood_extract ω hω s
    have hsp : stepProb H A ω s = (graphPmCount (peelGraph A ω s.1) : ℝ)⁻¹ := by
      unfold stepProb; simp only [hgood_s, hpm_s, and_self, ↓reduceIte, hωs, hMadj, implies_true]
    have hpos : (0 : ℝ) < (graphPmCount (peelGraph A ω s.1) : ℝ) := by exact_mod_cast hpm_s
    rw [hsp, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
  have hcol_ge_sum : (∑ ω ∈ goodSet, peelWeight H A ω * Real.exp (logPmSum ω)) ≤ (colCount K A : ℝ) := by
    rw [Finset.sum_congr rfl hweight_cancel, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard_le_col
  have hcol_pos : (0 : ℝ) < (colCount K A : ℝ) := by
    have hsum_pos : 0 < ∑ ω ∈ goodSet, peelWeight H A ω * Real.exp (logPmSum ω) := by
      rw [Finset.sum_congr rfl hweight_cancel, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : goodSet.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hP_pos; linarith
      exact_mod_cast Finset.card_pos.mpr hne
    exact lt_of_lt_of_le hsum_pos hcol_ge_sum
  have hjensen := (discrete_jensen_log_exp goodSet (peelWeight H A) logPmSum
    (fun ω _ => peelWeight_nonneg H A ω) hP_pos).trans
    (Real.log_le_log (by
      rw [Finset.sum_congr rfl hweight_cancel, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : goodSet.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hP_pos; linarith
      exact_mod_cast Finset.card_pos.mpr hne) hcol_ge_sum)
  -- Bound log P ≥ -1!
  have hlogP_ge : -(1 : ℝ) ≤ Real.log (∑ ω ∈ goodSet, peelWeight H A ω) := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (∑ ω ∈ goodSet, peelWeight H A ω) :=
      Real.log_le_log (by norm_num) hP_good_ge
    have h2 : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  -- Pointwise lower bound on logPmSum ω for every ω ∈ goodSet using prop_3_4_direct_trace_reg!
  have hlogPm_pt : ∀ ω ∈ goodSet,
      (N : ℝ) * (gRate H - gRate D) -
        ∑ s : Fin K, ((1 / 6 : ℝ) * |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3)| +
          C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2))) ≤
      logPmSum ω := by
    intro ω hω
    have ⟨hgood, hpw⟩ := (Finset.mem_filter.mp hω).2
    -- Rewrite N * (gRate H - gRate D) = ∑ s : Fin K, N * (gRate (H - s) - gRate (H - s - 1))!
    have htele : (N : ℝ) * (gRate H - gRate D) =
        ∑ s : Fin K, (N : ℝ) * (gRate (H - s.1) - gRate (H - s.1 - 1)) := by
      rw [← Finset.mul_sum, ← sum_gRate_diff_Icc (by omega : D ≤ H)]
      congr 1
      refine Finset.sum_bij (fun r hr => ⟨H - r, by rw [Finset.mem_Icc] at hr; dsimp [K]; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ hEq
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro s _; exact ⟨H - s.1, Finset.mem_Icc.mpr (by dsimp [K] at s; omega), Fin.ext (by dsimp only; dsimp [K] at s; omega)⟩
      · intro r hr; rw [Finset.mem_Icc] at hr; simp [show H - (H - r) = r by omega]
    rw [htele, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have hreg_s := hdeg_active ω K le_rfl hpw hgood s.1 s.2.le
    have hgood_s := isGoodUpTo_mono s.2.le hgood
    have hp34_s := (hgood_props ω s hreg_s hgood_s).2.2.2
    -- Bound tr(B_s^4) ≤ ‖B_s‖^2 * tr(B_s^2) ≤ 1999 * log N * (N / t^2)!
    let t : ℕ := H - s.1
    let B_s := centeredAdjMat (peelGraph A ω s.1) (t : ℝ)
    have ht_ge_D : D ≤ t := by dsimp [t, K] at s ⊢; omega
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : (D : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_D
      linarith
    have htr4_le : Matrix.trace (B_s ^ 4) ≤ 1999 * Real.log (N : ℝ) * ((N : ℝ) / (t : ℝ) ^ 2) := by
      have h1 := trace_pow_four_le_opNorm_sq_mul_trace_sq B_s (centeredAdjMat_symm _ _)
      have htr2 : Matrix.trace (B_s ^ 2) ≤ 2 * ((N : ℝ) / (t : ℝ)) := by
        have ht_le_N1 : (t : ℝ) ≤ (N : ℝ) - 1 := by
          have : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le H s.1)
          have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) / 10 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
          linarith
        have := trace_sq_le_row_entry B_s (centeredAdjMat_symm _ _) (by positivity)
          (fun a => centeredAdjMat_rowSum_abs_le _ ht_pos ht_le_N1 a (by rw [hreg_s a]))
          (fun a b => centeredAdjMat_entry_le _ ht_pos ht_le_N1 a b)
        linarith [show (N : ℝ) * 2 * (1 / (t : ℝ)) = 2 * ((N : ℝ) / (t : ℝ)) by ring]
      have htr2_nn : 0 ≤ Matrix.trace (B_s ^ 2) := by
        rw [sq, Matrix.trace_mul_comm, Matrix.trace]
        refine Finset.sum_nonneg fun a _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_nonneg fun b _ => ?_
        have hsym : B_s b a = B_s a b := by
          simpa [B_s, Matrix.transpose_apply] using
            congrFun (congrFun (centeredAdjMat_symm (peelGraph A ω s.1) (t : ℝ)) a) b
        rw [hsym]; exact mul_self_nonneg (B_s a b)
      have hB_norm : matOpNorm B_s ≤ 31 * Real.sqrt (Real.log (N : ℝ) / (t : ℝ)) := by
        have hdiff := matOpNorm_centeredAdjMat_sub_Z_le (by omega) (by omega) (peelGraph A ω s.1) hreg_s
        have htri : matOpNorm B_s ≤ matOpNorm (peelZ H A ω s.1) + 2 / (N : ℝ) := by
          have := matOpNorm_add_le (peelZ H A ω s.1) (B_s - peelZ H A ω s.1)
          rw [add_sub_cancel] at this
          change matOpNorm (B_s - peelZ H A ω s.1) ≤ 2 / (N : ℝ) at hdiff
          linarith
        have hZs := hgood_s s.1 le_rfl
        have h2N : 2 / (N : ℝ) ≤ Real.sqrt (Real.log (N : ℝ) / (t : ℝ)) := by
          rw [Real.le_sqrt (by positivity) (by positivity), div_pow, div_le_div_iff₀ (sq_pos_of_pos hNR_pos) ht_pos]
          have ht_le_N : (t : ℝ) ≤ (N : ℝ) := by
            have : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le H s.1)
            exact this.trans (hH_le_sqrt.trans (by rw [Real.sqrt_le_left hNR_pos.le]; nlinarith))
          nlinarith [hNR_ge100, hlogN_ge1]
        linarith
      have hB_sq : (matOpNorm B_s) ^ 2 ≤ 961 * (Real.log (N : ℝ) / (t : ℝ)) := by
        calc (matOpNorm B_s) ^ 2 ≤ (31 * Real.sqrt (Real.log (N : ℝ) / (t : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (matOpNorm_nonneg _) hB_norm 2
          _ = 961 * (Real.log (N : ℝ) / (t : ℝ)) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      calc Matrix.trace (B_s ^ 4)
          ≤ (matOpNorm B_s) ^ 2 * Matrix.trace (B_s ^ 2) := h1
        _ ≤ (961 * (Real.log (N : ℝ) / (t : ℝ))) * (2 * ((N : ℝ) / (t : ℝ))) :=
            mul_le_mul hB_sq htr2 htr2_nn (by positivity)
        _ = 1922 * Real.log (N : ℝ) * ((N : ℝ) / (t : ℝ) ^ 2) := by ring
        _ ≤ 1999 * Real.log (N : ℝ) * ((N : ℝ) / (t : ℝ) ^ 2) := by
            nlinarith [show 0 ≤ Real.log (N : ℝ) * ((N : ℝ) / (t : ℝ) ^ 2) by positivity]
    have htr_tot : (N : ℝ) / (t : ℝ) ^ 2 + Matrix.trace (B_s ^ 4) ≤
        2000 * Real.log (N : ℝ) * ((N : ℝ) / (t : ℝ) ^ 2) := by
      have : (N : ℝ) / (t : ℝ) ^ 2 ≤ Real.log (N : ℝ) * ((N : ℝ) / (t : ℝ) ^ 2) := by
        nlinarith [show 0 ≤ (N : ℝ) / (t : ℝ) ^ 2 by positivity]
      linarith
    have hlo := (abs_le.mp hp34_s).1
    have habs3 : -(Matrix.trace (B_s ^ 3)) ≤ |Matrix.trace (B_s ^ 3)| := neg_le_abs _
    have habs3' : Matrix.trace (B_s ^ 3) ≤ |Matrix.trace (B_s ^ 3)| := le_abs_self _
    nlinarith
  -- Average hlogPm_pt over goodSet (dividing by P ≥ 1/2) and apply hpeel_cubic!
  have havg_lo : (N : ℝ) * (gRate H - gRate D) -
      2 * (∑ s : Fin K, ((1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) +
        C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2)))) ≤
      (∑ ω ∈ goodSet, peelWeight H A ω * logPmSum ω) / (∑ ω ∈ goodSet, peelWeight H A ω) := by
    set P := ∑ ω ∈ goodSet, peelWeight H A ω
    rw [le_div_iff₀ hP_pos]
    have h1 : P * ((N : ℝ) * (gRate H - gRate D)) -
        ∑ s : Fin K, ((1 / 6 : ℝ) * (∑ ω ∈ goodSet, peelWeight H A ω *
            |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3)|) +
          P * (C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2)))) ≤
        ∑ ω ∈ goodSet, peelWeight H A ω * logPmSum ω := by
      calc _ = ∑ ω ∈ goodSet, peelWeight H A ω * ((N : ℝ) * (gRate H - gRate D) -
                ∑ s : Fin K, ((1 / 6 : ℝ) * |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3)| +
                  C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2)))) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ ∑ ω ∈ goodSet, peelWeight H A ω * logPmSum ω :=
            Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hlogPm_pt ω hω) (peelWeight_nonneg H A ω)
    have hP_le1 : P ≤ 1 := by
      rw [← peelWeight_sum_eq_one H A]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => peelWeight_nonneg H A ω)
    have h2 : ∑ s : Fin K, ((1 / 6 : ℝ) * (∑ ω ∈ goodSet, peelWeight H A ω *
            |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3)|) +
          P * (C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2)))) ≤
        (2 * P) * ∑ s : Fin K, ((1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) +
          C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hpc := hpeel_cubic s
      have hterm1 : (1 / 6 : ℝ) * (∑ ω ∈ goodSet, peelWeight H A ω *
            |Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3)|) ≤
          (2 * P) * ((1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2))) := by
        have h2P : 1 ≤ 2 * P := by linarith
        nlinarith [show 0 ≤ (1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) by positivity]
      have hterm2 : P * (C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2))) ≤
          (2 * P) * (C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2))) := by
        nlinarith [show 0 ≤ C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2)) by positivity]
      linarith
    nlinarith
  -- Sum the error terms over s : Fin K!
  have hsum_inv2 : ∑ s : Fin K, ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2) ≤ 2 * ((N : ℝ) / (D : ℝ)) := by
    have hbij : ∑ s : Fin K, ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2) =
        (N : ℝ) * ∑ r ∈ Finset.Icc (D + 1) H, (1 : ℝ) / (r : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (s : Fin K) _ => H - s.1) ?_ ?_ ?_ ?_
      · intro s _; rw [Finset.mem_Icc]; dsimp [K] at s; omega
      · intro s₁ _ s₂ _ hEq; exact Fin.ext (by dsimp [K] at s₁ s₂; omega)
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨⟨H - r, by dsimp [K]; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro s _; ring
    rw [hbij]
    have h1 := sum_inv_sq_Icc_le (D := D) (H := H) (by omega) (by omega)
    calc (N : ℝ) * ∑ r ∈ Finset.Icc (D + 1) H, (1 : ℝ) / (r : ℝ) ^ 2
        ≤ (N : ℝ) * (2 / (D : ℝ)) := mul_le_mul_of_nonneg_left h1 hNR_pos.le
      _ = 2 * ((N : ℝ) / (D : ℝ)) := by ring
  have hK_le_H : (K : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le H D)
  have hNH_le_ND : (N : ℝ) / (H : ℝ) ≤ (N : ℝ) / (D : ℝ) :=
    div_le_div_of_nonneg_left hNR_pos.le (by linarith) (by exact_mod_cast (by omega : D ≤ H))
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr_tot : 1 + 2 * (∑ s : Fin K, ((1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) +
        C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2)))) ≤
      C_peel * Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ) + (H : ℝ)) := by
    have hsum_eval : ∑ s : Fin K, ((1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) +
          C_p34 * (1 + 2000 * Real.log (N : ℝ) * ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2))) =
        (K : ℝ) * ((1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) + C_p34) +
        (2000 * C_p34 * Real.log (N : ℝ)) * ∑ s : Fin K, ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring_nf
    rw [hsum_eval]
    have hK_H2 : (K : ℝ) * ((N : ℝ) / (H : ℝ) ^ 2) ≤ (N : ℝ) / (D : ℝ) := by
      calc (K : ℝ) * ((N : ℝ) / (H : ℝ) ^ 2)
          ≤ (H : ℝ) * ((N : ℝ) / (H : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hK_le_H (by positivity)
        _ = (N : ℝ) / (H : ℝ) := by field_simp [hH_pos.ne']
        _ ≤ (N : ℝ) / (D : ℝ) := hNH_le_ND
    have htermA : (K : ℝ) * ((1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) + C_p34) ≤
        (6 + C_p34 + C_3 * Real.exp 2) * (H : ℝ) + (C_3 * Real.exp 2) * ((N : ℝ) / (D : ℝ)) := by
      have hrew : (K : ℝ) * ((1 / 6 : ℝ) * (32 + 4 * Real.exp 2 * C_3 * (1 + (N : ℝ) / (H : ℝ) ^ 2)) + C_p34) =
          (K : ℝ) * (16 / 3 + (2 / 3) * Real.exp 2 * C_3 + C_p34) +
          ((2 / 3) * Real.exp 2 * C_3) * ((K : ℝ) * ((N : ℝ) / (H : ℝ) ^ 2)) := by ring
      rw [hrew]
      have hC3e : 0 < C_3 * Real.exp 2 := mul_pos hC3 (Real.exp_pos 2)
      have h1 : (K : ℝ) * (16 / 3 + (2 / 3) * Real.exp 2 * C_3 + C_p34) ≤
          (H : ℝ) * (6 + C_p34 + C_3 * Real.exp 2) :=
        mul_le_mul hK_le_H (by linarith) (by positivity) hH_pos.le
      have h2 : ((2 / 3) * Real.exp 2 * C_3) * ((K : ℝ) * ((N : ℝ) / (H : ℝ) ^ 2)) ≤
          (C_3 * Real.exp 2) * ((N : ℝ) / (D : ℝ)) :=
        mul_le_mul (by linarith) hK_H2 (by positivity) hC3e.le
      linarith
    have htermB : (2000 * C_p34 * Real.log (N : ℝ)) * ∑ s : Fin K, ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2) ≤
        4000 * C_p34 * Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ)) := by
      calc (2000 * C_p34 * Real.log (N : ℝ)) * ∑ s : Fin K, ((N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2)
          ≤ (2000 * C_p34 * Real.log (N : ℝ)) * (2 * ((N : ℝ) / (D : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_inv2 (by positivity)
        _ = 4000 * C_p34 * Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ)) := by ring
    have h1_le_H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    have hND_nn : 0 ≤ (N : ℝ) / (D : ℝ) := by positivity
    have hC3e_pos : 0 < C_3 * Real.exp 2 := mul_pos hC3 (Real.exp_pos 2)
    have hlog_ge : ∀ x : ℝ, 0 ≤ x → x ≤ Real.log (N : ℝ) * x := fun x hx => by nlinarith
    have h1_log : (1 : ℝ) ≤ Real.log (N : ℝ) * (H : ℝ) := by nlinarith
    have hA_H : (6 + C_p34 + C_3 * Real.exp 2) * (H : ℝ) ≤
        Real.log (N : ℝ) * ((6 + C_p34 + C_3 * Real.exp 2) * (H : ℝ)) := hlog_ge _ (by positivity)
    have hA_ND : (C_3 * Real.exp 2) * ((N : ℝ) / (D : ℝ)) ≤
        Real.log (N : ℝ) * ((C_3 * Real.exp 2) * ((N : ℝ) / (D : ℝ))) := hlog_ge _ (by positivity)
    have hmain : 1 + 2 * ((6 + C_p34 + C_3 * Real.exp 2) * (H : ℝ) + (C_3 * Real.exp 2) * ((N : ℝ) / (D : ℝ)) +
          4000 * C_p34 * Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ))) ≤
        C_peel * Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ) + (H : ℝ)) := by
      have hLHS_le : 1 + 2 * ((6 + C_p34 + C_3 * Real.exp 2) * (H : ℝ) + (C_3 * Real.exp 2) * ((N : ℝ) / (D : ℝ)) +
            4000 * C_p34 * Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ))) ≤
          Real.log (N : ℝ) * ((13 + 2 * C_p34 + 2 * (C_3 * Real.exp 2)) * (H : ℝ) +
            (8000 * C_p34 + 2 * (C_3 * Real.exp 2)) * ((N : ℝ) / (D : ℝ))) := by linarith
      have hRHS_eq : C_peel * Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ) + (H : ℝ)) =
          Real.log (N : ℝ) * ((100 + 40000 * C_p34 + 200 * (C_3 * Real.exp 2)) * (H : ℝ) +
            (100 + 40000 * C_p34 + 200 * (C_3 * Real.exp 2)) * ((N : ℝ) / (D : ℝ))) := by
        dsimp [C_peel]; ring
      rw [hRHS_eq]
      refine hLHS_le.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith))
      · exact mul_le_mul_of_nonneg_right (by linarith) hH_pos.le
      · exact mul_le_mul_of_nonneg_right (by linarith) hND_nn
    linarith
  linarith
  

end PeelSteps

/-! ### Part 3: Main Theorem 3.6 (`thm:fixed-expander-peel`, `paper.tex` lines 800–883) -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 3.6 (`thm:fixed-expander-peel`, `paper.tex` lines 800–815)**:
    Fix `0 < δ < α < 1/2` and positive constants `0 < c_H⁻ ≤ c_H⁺`, `C_spec`, `C_3`.
    There exist `N₀` and `C_peel > 0` such that for all even `N = 2m ≥ N₀`, every integer `H` with
    `c_H⁻ N^α ≤ H ≤ c_H⁺ N^α`, `D = 2 ⌈N^δ / 2⌉`, `K = H - D`, and EVERY single fixed `H`-regular
    simple graph `A` on `Fin (2m)` satisfying
    `‖A - H Π‖ ≤ C_spec √H` and `tr(A^3) ≤ 4 C_3 (N H + H^3)`,
    the number `colCount K A` of ordered `K`-tuples of pairwise edge-disjoint perfect matchings of `A` obeys
    `log(colCount K A) ≥ N (gRate H - gRate D) - C_peel * (log N) * (N / D + H)`. -/
theorem theorem_3_6_fixed_expander_peel
    {δ α c_H_lo c_H_hi C_spec C_3 : ℝ}
    (hδ_pos : 0 < δ) (hδα : δ < α) (hα_lt : α < 1 / 2)
    (hc_lo : 0 < c_H_lo) (_hc_le : c_H_lo ≤ c_H_hi)
    (hCspec : 0 < C_spec) (hC3 : 0 < C_3) :
    ∃ (N₀ : ℕ) (C_peel : ℝ), 0 < C_peel ∧
      ∀ (m H : ℕ) (A : SimpleGraph (Fin (2 * m))) [DecidableRel A.Adj],
        let N : ℕ := 2 * m
        let D : ℕ := 2 * Nat.ceil ((N : ℝ) ^ δ / 2)
        N₀ ≤ N →
        c_H_lo * (N : ℝ) ^ α ≤ (H : ℝ) → (H : ℝ) ≤ c_H_hi * (N : ℝ) ^ α →
        (∀ v : Fin N, A.degree v = H) →
        matOpNorm (graphAdjMat A - (H : ℝ) • uniformProj N) ≤ C_spec * Real.sqrt (H : ℝ) →
        Matrix.trace (graphAdjMat A ^ 3) ≤ 4 * C_3 * ((N : ℝ) * (H : ℝ) + (H : ℝ) ^ 3) →
        ((N : ℝ) * (gRate H - gRate D) -
          C_peel * Real.log (N : ℝ) * ((N : ℝ) / (D : ℝ) + (H : ℝ))) ≤
          Real.log (colCount (H - D) A : ℝ) := by
  classical
  -- Obtain Lemma 3.5 (with κ = δ, K₀ = 30) and Proposition 3.4 regular (with κ = δ)!
  have hδ_le_half : δ ≤ 1 / 2 := le_of_lt (hδα.trans hα_lt)
  obtain ⟨N_marg, C_marg, hCmarg_pos, hmarg⟩ := lemma_3_5_edge_marginal (κ := δ) (K₀ := 30) hδ_pos (by norm_num)
  obtain ⟨N_p34, C_p34, hCp34_pos, hp34⟩ := prop_3_4_direct_trace_reg (κ := δ) hδ_pos hδ_le_half
  -- Choose N₀ large enough so ALL asymptotic inequalities hold with room to spare!
  -- Specifically we need (for N ≥ N₀):
  -- (1) N ≥ max N_marg N_p34, N ≥ 100, log N ≥ 1
  -- (2) H ≤ √N (since α < 1/2 ⇒ c_H_hi * N^α ≤ N^{1/2})
  -- (3) D + 4 ≤ H (since δ < α ⇒ 2 * N^δ + 6 ≤ c_H_lo * N^α)
  -- (4) C_spec ≤ √(log N) (so ‖Z_0‖ ≤ C_spec / √H ≤ √(log N / H))
  -- (5) C_marg ≤ √(D * log N) (so C_marg / t ≤ √(log N / t) for all t ≥ D)
  -- (6) 30 √(log N / D) + 2 / N ≤ 2 D^{-1/3} (so ‖B_{C_t}‖ ≤ 2 t^{-1/3} at all good states!)
  -- (7) 112 √(log N / D) ≤ 1 (so Matrix Freedman denominator 8/r + (4/r)(28/3)√(log N/r) ≤ 9/r ⇒ exponent ≥ 43 log N!)
  -- (8) 3 * C_marg ≤ D (so triangle survival error ∏ (1 + 3 C_marg / (t(t-3))) ≤ exp(6 C_marg / D) ≤ exp 2!)
  -- (9) 2 * H * N * N^(-43) ≤ 1/2 (so ℙ(¬ isGoodState K) ≤ 1/2!)
  -- Helper: for any a > 0, C > 0, there exists N_cut such that ∀ N ≥ N_cut, C ≤ N^a!
  have hex_rpow : ∀ (a C : ℝ), 0 < a → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → C ≤ (N : ℝ) ^ a := fun a C ha => by
    refine ⟨Nat.ceil ((max C 1) ^ (1 / a)) + 1, fun N hN => ?_⟩
    have h1 : (max C 1) ^ (1 / a) ≤ (N : ℝ) := by
      have h2 : (max C 1) ^ (1 / a) ≤ (Nat.ceil ((max C 1) ^ (1 / a)) : ℝ) := Nat.le_ceil _
      exact h2.trans (by exact_mod_cast (by omega : Nat.ceil ((max C 1) ^ (1 / a)) ≤ N))
    have hpow : max C 1 = ((max C 1) ^ (1 / a)) ^ a := by
      rw [← Real.rpow_mul (by positivity)]; field_simp [ha.ne']; simp
    calc C ≤ max C 1 := le_max_left _ _
      _ = ((max C 1) ^ (1 / a)) ^ a := hpow
      _ ≤ (N : ℝ) ^ a := Real.rpow_le_rpow (by positivity) h1 ha.le
  -- Also log N ≤ (1 / ε) * N^ε for any ε > 0!
  have hlog_le_rpow : ∀ (ε : ℝ), 0 < ε → ∀ (x : ℝ), 1 ≤ x → Real.log x ≤ (1 / ε) * x ^ ε := fun ε hε x hx => by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) ε)
    rw [Real.log_rpow (by linarith : 0 < x)] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]; linarith
  obtain ⟨M_H_sqrt, hM_H_sqrt⟩ := hex_rpow (1 / 2 - α) c_H_hi (by linarith)
  obtain ⟨M_DH, hM_DH⟩ := hex_rpow (α - δ) ((8 + 2) / c_H_lo) (by linarith)
  obtain ⟨M_D_big, hM_D_big⟩ := hex_rpow δ (max (max (6 * C_marg) (C_marg ^ 2)) 100) hδ_pos
  -- For (6) and (7): use log N ≤ (4 / δ) * N^(δ / 4), so log N / D ≤ (4 / δ) * N^(-3δ/4),
  -- and we need (32 * √(log N / D)) ≤ D^(-1/3) (since D ≥ N^δ ⇒ D^(1/6) = N^(δ/6), wait:
  -- t^(1/3) * √(log N / t) = √(log N) * t^(-1/6) ≤ √((6/δ) N^(δ/6)) * N^(-δ/6) = √(6/δ) * N^(-δ/12)!!
  -- WHOA! Using ε = δ / 6: log N ≤ (6 / δ) * N^(δ / 6), so:
  -- log N / N^(δ / 3) ≤ (6 / δ) * N^(-δ / 6) → 0!
  obtain ⟨M_log_D, hM_log_D⟩ := hex_rpow (δ / 6) (max (100000 * (6 / δ)) (100000 * (6 / δ))) (by positivity)
  let M_spec : ℕ := Nat.ceil (Real.exp (C_spec ^ 2)) + 1
  let N₀ : ℕ := max (max (max N_marg N_p34) (max M_H_sqrt M_DH))
    (max (max M_D_big M_log_D) (max M_spec 100))
  -- Explicit C_peel depending ONLY on C_p34, C_3, C_marg!
  let C_peel : ℝ := 100 + 20 * C_p34 * 2000 + 200 * C_3 * Real.exp 2
  refine ⟨N₀, C_peel, by positivity, ?_⟩
  intro m H A _ N D hN hH_lo hH_hi hA_reg hA_spec hA_tri
  -- Extract all N₀ bounds cleanly!
  have hN_marg : N_marg ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN_p34 : N_p34 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN_Hsqrt : M_H_sqrt ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN_DH : M_DH ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN_Dbig : M_D_big ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN_logD : M_log_D ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN_spec : M_spec ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hN_100 : 100 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hNR_ge100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_100
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNR_pos]; linarith [Real.exp_one_lt_d9]
  -- Bounds on D and H:
  have hD_lo : (N : ℝ) ^ δ ≤ (D : ℝ) := by
    dsimp [D]; push_cast
    have h1 := Nat.le_ceil ((N : ℝ) ^ δ / 2)
    linarith
  have hD_hi : (D : ℝ) ≤ (N : ℝ) ^ δ + 2 := by
    dsimp [D]; push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) ^ δ / 2 by positivity)
    linarith
  have hD_ge_big : max (max (6 * C_marg) (C_marg ^ 2)) 100 ≤ (D : ℝ) :=
    (hM_D_big N hN_Dbig).trans hD_lo
  have hD_ge100 : (100 : ℝ) ≤ (D : ℝ) := (le_max_right _ _).trans hD_ge_big
  have hD_ge100_nat : 100 ≤ D := by exact_mod_cast hD_ge100
  have hD_ge_6Cmarg : 6 * C_marg ≤ (D : ℝ) := le_trans (le_max_left _ _) ((le_max_left _ _).trans hD_ge_big)
  have hD_ge_Cmarg2 : C_marg ^ 2 ≤ (D : ℝ) := le_trans (le_max_right _ _) ((le_max_left _ _).trans hD_ge_big)
  have hH_le_sqrt : (H : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 := hM_H_sqrt N hN_Hsqrt
    have h2 : c_H_hi * (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc c_H_hi * (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 / 2 - α) * (N : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNR_pos.le _)
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNR_pos]; congr 1; ring
    rw [Real.sqrt_eq_rpow]; exact hH_hi.trans h2
  have hDH_gap : (D : ℝ) + 6 ≤ (H : ℝ) := by
    have h1 := hM_DH N hN_DH
    have h2 : 10 * (N : ℝ) ^ δ ≤ c_H_lo * (N : ℝ) ^ α := by
      have h3 : (10 / c_H_lo) * (N : ℝ) ^ δ ≤ (N : ℝ) ^ α := by
        calc (10 / c_H_lo) * (N : ℝ) ^ δ ≤ (N : ℝ) ^ (α - δ) * (N : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNR_pos.le _)
          _ = (N : ℝ) ^ α := by rw [← Real.rpow_add hNR_pos]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h3 hc_lo.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hc_lo.ne'] at this
    have hNδ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by linarith) hδ_pos.le
    linarith
  have hD_lt_H : D + 4 ≤ H := by
    have : (D + 4 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  let K : ℕ := H - D
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  -- Key log N / D^(1/3) bound (used for BOTH ‖B_t‖ ≤ 2 t^(-1/3) and Matrix Freedman denominator)!
  have hlogN_div_D13 : Real.log (N : ℝ) / ((D : ℝ) ^ (1 / 3 : ℝ)) ≤ 1 / 100000 := by
    have h1 : Real.log (N : ℝ) ≤ (6 / δ) * (N : ℝ) ^ (δ / 6) := by
      have := hlog_le_rpow (δ / 6) (by positivity) (N : ℝ) (by linarith)
      simpa [one_div_div] using this
    have h2 : 100000 * (6 / δ) ≤ (N : ℝ) ^ (δ / 6) := le_trans (le_max_left _ _) (hM_log_D N hN_logD)
    have h3 : (N : ℝ) ^ (δ / 3) ≤ (D : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show δ / 3 = δ * (1 / 3 : ℝ) by ring, Real.rpow_mul hNR_pos.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hNR_pos.le _) hD_lo (by norm_num)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have h4 : (N : ℝ) ^ (δ / 3) = (N : ℝ) ^ (δ / 6) * (N : ℝ) ^ (δ / 6) := by
      rw [← Real.rpow_add hNR_pos]; congr 1; ring
    have h5 : (6 / δ) * (N : ℝ) ^ (δ / 6) ≤ (1 / 100000 : ℝ) * ((N : ℝ) ^ (δ / 6) * (N : ℝ) ^ (δ / 6)) := by
      have := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNR_pos.le (δ / 6))
      linarith
    have h6 : (1 / 100000 : ℝ) * (N : ℝ) ^ (δ / 3) ≤ (1 / 100000 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    linarith
  have hsqrt_logN_D : Real.sqrt (Real.log (N : ℝ) / (D : ℝ)) ≤ 1 / 300 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have hD13_le_D : (D : ℝ) ^ (1 / 3 : ℝ) ≤ (D : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (D : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc Real.log (N : ℝ) / (D : ℝ)
        ≤ Real.log (N : ℝ) / (D : ℝ) ^ (1 / 3 : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos (by linarith) _) hD13_le_D
      _ ≤ 1 / 100000 := hlogN_div_D13
      _ ≤ (1 / 300 : ℝ) ^ 2 := by norm_num
  have hCspec_le_log : C_spec ≤ Real.sqrt (Real.log (N : ℝ)) := by
    rw [Real.le_sqrt hCspec.le (by linarith), Real.le_log_iff_exp_le hNR_pos]
    have h1 : Real.exp (C_spec ^ 2) ≤ (M_spec : ℝ) := by
      dsimp [M_spec]; push_cast; linarith [Nat.le_ceil (Real.exp (C_spec ^ 2))]
    exact h1.trans (by exact_mod_cast hN_spec)
  -- Helper: degree invariant for active trajectories!
  have hdeg_active : ∀ (ω : PeelOmega A K) (s : ℕ) (hs : s ≤ K),
      0 < peelWeight H A ω → IsGoodUpTo H A ω s →
      (∀ j ≤ s, ∀ v : Fin N, (peelGraph A ω j).degree v = H - j) := by
    -- Prove by induction on j ≤ s!
    intro ω s hs hpw hgood j hj
    induction j with
    | zero =>
      intro v
      have hnb : (peelGraph A ω 0).neighborFinset v = A.neighborFinset v := by
        ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]; rfl
      rw [← hA_reg v, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hnb]
      exact (Nat.sub_zero _).symm
    | succ j ihj =>
      have hjlt : j < K := by omega
      have hreg_j : ∀ v : Fin N, (peelGraph A ω j).degree v = H - j := ihj (by omega)
      have hsp_pos : 0 < stepProb H A ω ⟨j, hjlt⟩ := by
        by_contra hle; push Not at hle
        have h0 : stepProb H A ω ⟨j, hjlt⟩ = 0 := le_antisymm hle (stepProb_nonneg H A ω _)
        have hpw0 : peelWeight H A ω = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨j, hjlt⟩) h0
        linarith
      -- Since IsGoodUpTo H A ω j holds, check that 0 < graphPmCount (peelGraph A ω j) via prop_3_4_direct_trace_reg!
      have hgood_j : IsGoodUpTo H A ω j := isGoodUpTo_mono (by omega) hgood
      have ht_lo : (N : ℝ) ^ δ ≤ ((H - j : ℕ) : ℝ) :=
        hD_lo.trans (by exact_mod_cast (show D ≤ H - j by dsimp [K] at hs; omega))
      have ht_hi : ((H - j : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
        (by exact_mod_cast (Nat.sub_le H j) : ((H - j : ℕ) : ℝ) ≤ (H : ℝ)).trans hH_le_sqrt
      have hB_op : matOpNorm (centeredAdjMat (peelGraph A ω j) ((H - j : ℕ) : ℝ)) ≤
          2 * ((H - j : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have hZj := hgood_j j le_rfl
        have hdiff := matOpNorm_centeredAdjMat_sub_Z_le (by omega) (show 1 ≤ H - j by dsimp [K] at hs; omega)
          (peelGraph A ω j) hreg_j
        have htri : matOpNorm (centeredAdjMat (peelGraph A ω j) ((H - j : ℕ) : ℝ)) ≤
            matOpNorm (peelZ H A ω j) + 2 / (N : ℝ) := by
          have := matOpNorm_add_le (peelZ H A ω j)
            (centeredAdjMat (peelGraph A ω j) ((H - j : ℕ) : ℝ) - peelZ H A ω j)
          rw [add_sub_cancel] at this
          change matOpNorm (centeredAdjMat (peelGraph A ω j) ((H - j : ℕ) : ℝ) - peelZ H A ω j) ≤ 2 / (N : ℝ) at hdiff
          linarith
        have ht_ge_D : (D : ℝ) ≤ ((H - j : ℕ) : ℝ) := by exact_mod_cast (show D ≤ H - j by dsimp [K] at hs; omega)
        have ht_pos : (0 : ℝ) < ((H - j : ℕ) : ℝ) := by linarith
        have h1 : 30 * Real.sqrt (Real.log (N : ℝ) / ((H - j : ℕ) : ℝ)) ≤ ((H - j : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [Real.rpow_neg ht_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
          have hsq : (30 * Real.sqrt (Real.log (N : ℝ) / ((H - j : ℕ) : ℝ)) * ((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ 1 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              ← Real.rpow_natCast (((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul ht_pos.le]
            have hpow : ((H - j : ℕ) : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ)) / ((H - j : ℕ) : ℝ) =
                (((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos,
                show (1 / 3 : ℝ) * (2 : ℕ) + (-1 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg ht_pos.le]
            have hrew : (30 : ℝ) ^ 2 * (Real.log (N : ℝ) / ((H - j : ℕ) : ℝ)) *
                ((H - j : ℕ) : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ)) =
                900 * (Real.log (N : ℝ) / ((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
              calc (30 : ℝ) ^ 2 * (Real.log (N : ℝ) / ((H - j : ℕ) : ℝ)) *
                    ((H - j : ℕ) : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ))
                  = 900 * Real.log (N : ℝ) *
                    (((H - j : ℕ) : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ)) / ((H - j : ℕ) : ℝ)) := by ring
                _ = 900 * Real.log (N : ℝ) * (((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by rw [hpow]
                _ = 900 * (Real.log (N : ℝ) / ((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by ring
            rw [hrew]
            have hmono : Real.log (N : ℝ) / ((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (N : ℝ) / (D : ℝ) ^ (1 / 3 : ℝ) :=
              div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
                (Real.rpow_le_rpow (by linarith) ht_ge_D (by norm_num))
            linarith [hlogN_div_D13]
          nlinarith [show 0 ≤ 30 * Real.sqrt (Real.log (N : ℝ) / ((H - j : ℕ) : ℝ)) * ((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ) by positivity]
        have h2 : 2 / (N : ℝ) ≤ ((H - j : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [Real.rpow_neg ht_pos.le, ← one_div, div_le_div_iff₀ hNR_pos (Real.rpow_pos_of_pos ht_pos _)]
          have ht_le_N : ((H - j : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow ht_pos.le (ht_hi.trans (by rw [Real.sqrt_le_left hNR_pos.le]; nlinarith)) (by norm_num)
          have hN13 : 2 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
            have hcub : (2 * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (N : ℝ) ^ 3 := by
              rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hNR_pos.le,
                show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
              have hN2 : (10000 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
              nlinarith
            exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hNR_pos.le hcub
          linarith
        linarith
      have hpm_j : 0 < graphPmCount (peelGraph A ω j) :=
        (hp34 N m (H - j) (peelGraph A ω j) hN_p34 (by dsimp [N]; linarith) (by dsimp [N]; linarith)
          ht_lo ht_hi hreg_j hB_op).1
      -- Since stepProb > 0 and active, ω ⟨j, hjlt⟩ MUST be `some M` with M ⊆ peelGraph A ω j!
      unfold stepProb at hsp_pos
      simp only [hgood_j, hpm_j, and_self, ↓reduceIte] at hsp_pos
      rcases hω : ω ⟨j, hjlt⟩ with _ | M
      · rw [hω] at hsp_pos; linarith
      · rw [hω] at hsp_pos
        have hM_in : ∀ u : Fin N, (peelGraph A ω j).Adj u (M.mate u) := by
          by_contra hnot; dsimp only [N] at hnot; simp only [hnot, ↓reduceIte] at hsp_pos; linarith
        intro v
        have hpg_succ : peelGraph A ω (j + 1) = removeMatching (peelGraph A ω j) M := by
          simp only [peelGraph, hjlt, ↓reduceDIte, hω]
        have hdeg_eq : (peelGraph A ω (j + 1)).degree v = (removeMatching (peelGraph A ω j) M).degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hpg_succ]
        rw [hdeg_eq, degree_removeMatching (peelGraph A ω j) M hM_in v, hreg_j v]; omega
  -- Note: at step 0, IsGoodUpTo H A ω 0 holds DETERMINISTICALLY for ALL ω!
  have hgood0 : ∀ ω : PeelOmega A K, IsGoodUpTo H A ω 0 := fun ω j hj => by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    dsimp [peelZ, peelGraph]
    have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
    have hrew : (1 / (H : ℝ)) • graphAdjMat A - uniformProj N =
        (1 / (H : ℝ)) • (graphAdjMat A - (H : ℝ) • uniformProj N) := by
      rw [smul_sub, smul_smul]; field_simp [hH_pos.ne']; simp
    rw [hrew, matOpNorm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / (H : ℝ)) * matOpNorm (graphAdjMat A - (H : ℝ) • uniformProj N)
        ≤ (1 / (H : ℝ)) * (C_spec * Real.sqrt (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_spec (by positivity)
      _ = C_spec / Real.sqrt (H : ℝ) := by
          rw [one_div, ← div_eq_inv_mul, show C_spec * Real.sqrt (H : ℝ) / (H : ℝ) = C_spec / Real.sqrt (H : ℝ) from by
            have hsq := Real.mul_self_sqrt hH_pos.le
            field_simp [hH_pos.ne', (Real.sqrt_pos.mpr hH_pos).ne']; exact Real.sq_sqrt hH_pos.le]
      _ ≤ Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (H : ℝ) :=
          div_le_div_of_nonneg_right hCspec_le_log (Real.sqrt_nonneg _)
      _ = Real.sqrt (Real.log (N : ℝ) / (H : ℝ)) := (Real.sqrt_div (by linarith) _).symm
      _ ≤ 30 * Real.sqrt (Real.log (N : ℝ) / (H : ℝ)) := by
          linarith [Real.sqrt_nonneg (Real.log (N : ℝ) / (H : ℝ))]
  -- Helper: on any good state (peelGraph A ω s with IsGoodUpTo s and positive prefix weight),
  -- both prop_3_4_direct_trace_reg and lemma_3_5_edge_marginal apply!
  have hgood_props : ∀ (ω : PeelOmega A K) (s : Fin K),
      (∀ v : Fin N, (peelGraph A ω s.1).degree v = H - s.1) →
      IsGoodUpTo H A ω s.1 →
      0 < graphPmCount (peelGraph A ω s.1) ∧
      matOpNorm (edgeMarginalMat (peelGraph A ω s.1) -
          (1 / ((H - s.1 : ℕ) : ℝ)) • graphAdjMat (peelGraph A ω s.1)) ≤
        C_marg / ((H - s.1 : ℕ) : ℝ) ∧
      (∀ x y : Fin N, (peelGraph A ω s.1).Adj x y →
        |edgeMarginal (peelGraph A ω s.1) x y - 1 / ((H - s.1 : ℕ) : ℝ)| ≤
          C_marg / ((H - s.1 : ℕ) : ℝ) ^ 2) ∧
      |Real.log (graphPmCount (peelGraph A ω s.1) : ℝ) -
        ((N : ℝ) * (gRate (H - s.1) - gRate (H - s.1 - 1)) -
          (1 / 6 : ℝ) * Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 3))| ≤
        C_p34 * (1 + (N : ℝ) / ((H - s.1 : ℕ) : ℝ) ^ 2 +
          Matrix.trace (centeredAdjMat (peelGraph A ω s.1) ((H - s.1 : ℕ) : ℝ) ^ 4)) := by
    intro ω s hreg_s hgood_s
    let t : ℕ := H - s.1
    have ht_ge_D : D ≤ t := by dsimp [t, K] at s ⊢; omega
    have ht_lo : (N : ℝ) ^ δ ≤ (t : ℝ) := hD_lo.trans (by exact_mod_cast ht_ge_D)
    have ht_hi : (t : ℝ) ≤ Real.sqrt (N : ℝ) :=
      (by exact_mod_cast (Nat.sub_le H s.1) : (t : ℝ) ≤ (H : ℝ)).trans hH_le_sqrt
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : (D : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_D
      linarith
    have hZs := hgood_s s.1 le_rfl
    have hB_op : matOpNorm (centeredAdjMat (peelGraph A ω s.1) (t : ℝ)) ≤ 2 * (t : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hdiff := matOpNorm_centeredAdjMat_sub_Z_le (by omega) (by omega) (peelGraph A ω s.1) hreg_s
      have htri : matOpNorm (centeredAdjMat (peelGraph A ω s.1) (t : ℝ)) ≤ matOpNorm (peelZ H A ω s.1) + 2 / (N : ℝ) := by
        have := matOpNorm_add_le (peelZ H A ω s.1) (centeredAdjMat (peelGraph A ω s.1) (t : ℝ) - peelZ H A ω s.1)
        rw [add_sub_cancel] at this
        change matOpNorm (centeredAdjMat (peelGraph A ω s.1) (t : ℝ) - peelZ H A ω s.1) ≤ 2 / (N : ℝ) at hdiff
        linarith
      have ht_ge_D_R : (D : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_D
      have h1 : 30 * Real.sqrt (Real.log (N : ℝ) / (t : ℝ)) ≤ (t : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg ht_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
        have hsq : (30 * Real.sqrt (Real.log (N : ℝ) / (t : ℝ)) * (t : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ≤ 1 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            ← Real.rpow_natCast ((t : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul ht_pos.le]
          have hpow : (t : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ)) / (t : ℝ) = ((t : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos,
              show (1 / 3 : ℝ) * (2 : ℕ) + (-1 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg ht_pos.le]
          have hrew : (30 : ℝ) ^ 2 * (Real.log (N : ℝ) / (t : ℝ)) * (t : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ)) =
              900 * (Real.log (N : ℝ) / (t : ℝ) ^ (1 / 3 : ℝ)) := by
            calc (30 : ℝ) ^ 2 * (Real.log (N : ℝ) / (t : ℝ)) * (t : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ))
                = 900 * Real.log (N : ℝ) * ((t : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℕ)) / (t : ℝ)) := by ring
              _ = 900 * Real.log (N : ℝ) * ((t : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by rw [hpow]
              _ = 900 * (Real.log (N : ℝ) / (t : ℝ) ^ (1 / 3 : ℝ)) := by ring
          rw [hrew]
          have hmono : Real.log (N : ℝ) / (t : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (N : ℝ) / (D : ℝ) ^ (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow (by linarith) ht_ge_D_R (by norm_num))
          linarith [hlogN_div_D13]
        nlinarith [show 0 ≤ 30 * Real.sqrt (Real.log (N : ℝ) / (t : ℝ)) * (t : ℝ) ^ (1 / 3 : ℝ) by positivity]
      have h2 : 2 / (N : ℝ) ≤ (t : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg ht_pos.le, ← one_div, div_le_div_iff₀ hNR_pos (Real.rpow_pos_of_pos ht_pos _)]
        have ht_le_N : (t : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow ht_pos.le (ht_hi.trans (by rw [Real.sqrt_le_left hNR_pos.le]; nlinarith)) (by norm_num)
        have hN13 : 2 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
          have hcub : (2 * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (N : ℝ) ^ 3 := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hNR_pos.le,
              show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
            have hN2 : (10000 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
            nlinarith
          exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hNR_pos.le hcub
        linarith
      linarith
    have ⟨hpm, hp34_bd⟩ := hp34 N m t (peelGraph A ω s.1) hN_p34 (by dsimp [N]; linarith) (by dsimp [N]; linarith)
      ht_lo ht_hi hreg_s hB_op
    have hspec_C : matOpNorm (graphAdjMat (peelGraph A ω s.1) - (t : ℝ) • uniformProj N) ≤
        30 * Real.sqrt ((t : ℝ) * Real.log (N : ℝ)) := by
      have hrew : graphAdjMat (peelGraph A ω s.1) - (t : ℝ) • uniformProj N = (t : ℝ) • peelZ H A ω s.1 := by
        dsimp [peelZ, t]; rw [smul_sub, smul_smul, mul_one_div_cancel ht_pos.ne', one_smul]
      rw [hrew, matOpNorm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      calc (t : ℝ) * matOpNorm (peelZ H A ω s.1)
          ≤ (t : ℝ) * (30 * Real.sqrt (Real.log (N : ℝ) / (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hZs ht_pos.le
        _ = 30 * Real.sqrt ((t : ℝ) * Real.log (N : ℝ)) := by
            rw [Real.sqrt_div (by linarith), Real.sqrt_mul ht_pos.le]
            have hsq := Real.mul_self_sqrt ht_pos.le
            field_simp [(Real.sqrt_pos.mpr ht_pos).ne']; nlinarith
    have ⟨hpt_marg, hop_marg⟩ := hmarg hN_marg (peelGraph A ω s.1) ht_lo hpm hreg_s hspec_C
    exact ⟨hpm, hop_marg, hpt_marg, hp34_bd⟩
  -- #### Step 1: Matrix Freedman Concentration (`ℙ_{Q_A}(¬ IsGoodUpTo K) ≤ 1 / 2`)
  have hfail_step := peel_step1_fail_bound A hCmarg_pos hCspec hN_100 hD_ge100 hD_ge100_nat
    hD_lt_H hD_ge_Cmarg2 hlogN_ge1 hsqrt_logN_D hCspec_le_log hA_spec hdeg_active hgood_props
  -- Union bound over r_idx ∈ {1, ..., K} gives ℙ(¬ IsGoodUpTo K) ≤ 1 / 2!
  have hbad_le_half : ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => ¬ IsGoodUpTo H A ω K),
      peelWeight H A ω ≤ 1 / 2 := by
    have hcov : Finset.univ.filter (fun ω : PeelOmega A K => ¬ IsGoodUpTo H A ω K) ⊆
        (Finset.Icc 1 K).biUnion (fun r_idx => Finset.univ.filter (fun ω : PeelOmega A K =>
          IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx)) := by
      intro ω hω
      have hnotK := (Finset.mem_filter.mp hω).2
      -- Find minimal r_idx ≥ 1 with ¬ IsGoodUpTo H A ω r_idx!
      have hex : ∃ r : ℕ, ¬ IsGoodUpTo H A ω r := ⟨K, hnotK⟩
      let r0 := Nat.find hex
      have hr0_not : ¬ IsGoodUpTo H A ω r0 := Nat.find_spec hex
      have hr0_le : r0 ≤ K := Nat.find_min' hex hnotK
      have hr0_pos : 1 ≤ r0 := by
        by_contra h0; push Not at h0
        have : r0 = 0 := by omega
        exact hr0_not (this ▸ hgood0 ω)
      have hr0_prev : IsGoodUpTo H A ω (r0 - 1) := by
        by_contra hnot; exact Nat.find_min hex (show r0 - 1 < r0 by omega) hnot
      exact Finset.mem_biUnion.mpr ⟨r0, Finset.mem_Icc.mpr ⟨hr0_pos, hr0_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_prev, hr0_not⟩⟩
    calc ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => ¬ IsGoodUpTo H A ω K), peelWeight H A ω
        ≤ ∑ ω ∈ (Finset.Icc 1 K).biUnion (fun r_idx => Finset.univ.filter (fun ω : PeelOmega A K =>
            IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx)), peelWeight H A ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun ω _ _ => peelWeight_nonneg H A ω)
      _ ≤ ∑ r_idx ∈ Finset.Icc 1 K, ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K =>
            IsGoodUpTo H A ω (r_idx - 1) ∧ ¬ IsGoodUpTo H A ω r_idx), peelWeight H A ω := by
          have hgen : ∀ (S : Finset ℕ) (f : ℕ → Finset (PeelOmega A K)),
              ∑ ω ∈ S.biUnion f, peelWeight H A ω ≤ ∑ r ∈ S, ∑ ω ∈ f r, peelWeight H A ω := by
            intro S f
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a s has ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert has]
              have hun : ∑ ω ∈ f a ∪ s.biUnion f, peelWeight H A ω ≤
                  ∑ ω ∈ f a, peelWeight H A ω + ∑ ω ∈ s.biUnion f, peelWeight H A ω := by
                have h1 := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := peelWeight H A)
                have hnn : 0 ≤ ∑ ω ∈ f a ∩ s.biUnion f, peelWeight H A ω :=
                  Finset.sum_nonneg fun ω _ => peelWeight_nonneg H A ω
                linarith
              exact hun.trans (add_le_add le_rfl ih)
          exact hgen _ _
      _ ≤ ∑ _r_idx ∈ Finset.Icc 1 K, (2 * (N : ℝ) * Real.exp (-40 * Real.log (N : ℝ))) :=
          Finset.sum_le_sum fun r_idx hr => hfail_step r_idx (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
      _ = (K : ℝ) * (2 * (N : ℝ) * Real.exp (-40 * Real.log (N : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ 1 / 2 := by
          have hK_le_N : (K : ℝ) ≤ (N : ℝ) := by
            have h1 : (K : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le H D)
            exact h1.trans (hH_le_sqrt.trans (by rw [Real.sqrt_le_left hNR_pos.le]; nlinarith))
          have hexp : Real.exp (-40 * Real.log (N : ℝ)) = ((N : ℝ) ^ 40)⁻¹ := by
            rw [neg_mul, Real.exp_neg, show (40 : ℝ) * Real.log (N : ℝ) = ((40 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
              Real.exp_natCast_mul, Real.exp_log hNR_pos]
          rw [hexp]
          have hN2 : (K : ℝ) * (2 * (N : ℝ) * ((N : ℝ) ^ 40)⁻¹) ≤ 2 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 40)⁻¹ := by
            calc (K : ℝ) * (2 * (N : ℝ) * ((N : ℝ) ^ 40)⁻¹)
                ≤ (N : ℝ) * (2 * (N : ℝ) * ((N : ℝ) ^ 40)⁻¹) :=
                  mul_le_mul_of_nonneg_right hK_le_N (by positivity)
              _ = 2 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 40)⁻¹ := by ring
          have hN3 : (N : ℝ) ^ 2 * ((N : ℝ) ^ 40)⁻¹ = ((N : ℝ) ^ 38)⁻¹ := by
            field_simp [(pow_pos hNR_pos 40).ne', (pow_pos hNR_pos 38).ne']
          have hN38 : (4 : ℝ) ≤ (N : ℝ) ^ 38 := by
            calc (4 : ℝ) ≤ (N : ℝ) ^ 1 := by rw [pow_one]; linarith
              _ ≤ (N : ℝ) ^ 38 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have hinv : ((N : ℝ) ^ 38)⁻¹ ≤ 1 / 4 := by
            rw [inv_le_comm₀ (pow_pos hNR_pos 38) (by norm_num)]; linarith
          linarith
  let goodSet : Finset (PeelOmega A K) :=
    Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω K ∧ 0 < peelWeight H A ω)
  have hP_good_ge : (1 / 2 : ℝ) ≤ ∑ ω ∈ goodSet, peelWeight H A ω := by
    have h1 : ∑ ω ∈ Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω K), peelWeight H A ω =
        ∑ ω ∈ goodSet, peelWeight H A ω := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω => 0 < peelWeight H A ω)]
      have h0 : ∑ ω ∈ (Finset.univ.filter (fun ω : PeelOmega A K => IsGoodUpTo H A ω K)).filter
            (fun ω => ¬ 0 < peelWeight H A ω), peelWeight H A ω = 0 :=
        Finset.sum_eq_zero fun ω hω => le_antisymm (not_lt.mp (Finset.mem_filter.mp hω).2) (peelWeight_nonneg H A ω)
      rw [h0, add_zero]
      congr 1; ext ω; simp [goodSet]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (PeelOmega A K))
      (fun ω => IsGoodUpTo H A ω K) (peelWeight H A)
    rw [peelWeight_sum_eq_one, h1] at hsplit
    linarith
  -- #### Step 2: Triangle Survival Recursion (`paper.tex` lines 845–864)
  have hpeel_cubic := peel_step2_cubic_bound A hCmarg_pos hC3 hN_100 hD_ge100 hD_ge100_nat
    hD_lt_H hD_ge_6Cmarg hA_tri hdeg_active hgood0 hgood_props
  -- #### Step 3: Pointwise `prop_3_4_direct_trace_reg` + Discrete Jensen (`paper.tex` lines 867–883)
  exact peel_step3_jensen_bound A hCp34_pos hC3 hN_100 hD_ge100 hD_ge100_nat hD_lt_H
    hH_le_sqrt hlogN_ge1 hdeg_active hgood_props hP_good_ge hpeel_cubic

end StsE2E
