module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import TSP.Wave17AntiprismFullSimplex
import TSP.Wave20SPClosingAnd2ECSS

/-!
Comparator Solution proving all six declarations of `PalomarAntiprismChallenge`
from `TSP.Wave17AntiprismFullSimplex` and `TSP.Wave20SPClosingAnd2ECSS` with zero `sorry`
and strictly standard axioms.
-/

@[expose] public section
namespace PalomarAntiprism
open Finset

/-! ## 1. Boundary States and Concrete Antiprism Strips `A_k - v` (`k ≥ 3`) -/

inductive BoundaryState : Type
  | s12 | s23 | s34 | s14 | s13 | s24 | J | P1 | P2
  deriving DecidableEq, Repr

instance : Fintype BoundaryState where
  elems := {.s12, .s23, .s34, .s14, .s13, .s24, .J, .P1, .P2}
  complete := fun x => by cases x <;> decide

def IsProbLaw (μ : BoundaryState → ℚ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1

def portActive (s : BoundaryState) (i : Fin 4) : Bool :=
  match s, i.val with
  | .s12, 0 | .s12, 1 => true
  | .s23, 1 | .s23, 2 => true
  | .s34, 2 | .s34, 3 => true
  | .s14, 0 | .s14, 3 => true
  | .s13, 0 | .s13, 2 => true
  | .s24, 1 | .s24, 3 => true
  | .J, _ | .P1, _ | .P2, _ => true
  | _, _ => false

def edgeDeg {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter fun e => v ∈ e).card

def EdgeReach {V : Type} (E : Finset (Sym2 V)) : V → V → Prop :=
  Relation.ReflTransGen fun u v => s(u, v) ∈ E

def edgeLoad {V : Type} [DecidableEq V] (tours : List (Finset (Sym2 V) × ℚ)) (e : Sym2 V) : ℚ :=
  ((tours.filter fun t => decide (e ∈ t.1)).map Prod.snd).sum

abbrev StripVertex (k : ℕ) := Fin (k - 1) ⊕ Fin k
abbrev topV {k : ℕ} (i : ℕ) (hi : i < k - 1) : StripVertex k := Sum.inl ⟨i, hi⟩
abbrev botV {k : ℕ} (j : ℕ) (hj : j < k) : StripVertex k := Sum.inr ⟨j, hj⟩

def antiprismAdj (k : ℕ) : StripVertex k → StripVertex k → Prop
  | Sum.inl i, Sum.inl i' => i.val + 1 = i'.val ∨ i'.val + 1 = i.val
  | Sum.inr j, Sum.inr j' =>
      j.val + 1 = j'.val ∨ j'.val + 1 = j.val ∨
      (j.val = 0 ∧ j'.val = k - 1) ∨ (j.val = k - 1 ∧ j'.val = 0)
  | Sum.inl i, Sum.inr j => j.val = i.val ∨ j.val = i.val + 1
  | Sum.inr j, Sum.inl i => j.val = i.val ∨ j.val = i.val + 1

instance (k : ℕ) : DecidableRel (antiprismAdj k) := fun u v => by
  cases u <;> cases v <;> unfold antiprismAdj <;> infer_instance

theorem antiprismAdj_symm (k : ℕ) : Std.Symm (antiprismAdj k) :=
  ⟨fun u => Sum.casesOn u
    (fun _ v => Sum.casesOn v
      (fun _ h => Or.elim h Or.inr Or.inl)
      (fun _ h => h))
    (fun _ v => Sum.casesOn v
      (fun _ h => h)
      (fun _ h => Or.elim h (fun h1 => Or.inr (Or.inl h1))
        (fun h2 => Or.elim h2 Or.inl
          (fun h3 => Or.elim h3
            (fun h4 => Or.inr (Or.inr (Or.inr ⟨h4.2, h4.1⟩)))
            (fun h4 => Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩)))))))⟩

theorem antiprismAdj_loopless (k : ℕ) (hk : 3 ≤ k) : Std.Irrefl (antiprismAdj k) :=
  ⟨fun u => Sum.casesOn u
    (fun i h => Or.elim h
      (Nat.ne_of_gt (Nat.lt_succ_self i.val))
      (Nat.ne_of_gt (Nat.lt_succ_self i.val)))
    (fun j h => Or.elim h
      (Nat.ne_of_gt (Nat.lt_succ_self j.val))
      (fun h2 => Or.elim h2
        (Nat.ne_of_gt (Nat.lt_succ_self j.val))
        (fun h3 => Or.elim h3
          (fun h4 => Nat.ne_of_lt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans (Nat.le_succ 2) hk))) (h4.1.symm.trans h4.2))
          (fun h4 => Nat.ne_of_lt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans (Nat.le_succ 2) hk))) (h4.2.symm.trans h4.1)))))⟩

def antiprismStrip (k : ℕ) (hk : 3 ≤ k) : SimpleGraph (StripVertex k) where
  Adj := antiprismAdj k
  symm := antiprismAdj_symm k
  loopless := antiprismAdj_loopless k hk

instance (k : ℕ) (hk : 3 ≤ k) : DecidableRel (antiprismStrip k hk).Adj :=
  inferInstanceAs (DecidableRel (antiprismAdj k))

theorem strip_lt_top0 {k : ℕ} (hk : 3 ≤ k) : 0 < k - 1 :=
  Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans (Nat.le_succ 2) hk))
theorem strip_lt_top1 {k : ℕ} (hk : 3 ≤ k) : k - 2 < k - 1 :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans (Nat.le_succ 2) hk)) (Nat.lt_succ_self 1)
theorem strip_lt_bot1 {k : ℕ} (hk : 3 ≤ k) : k - 1 < k :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk) Nat.zero_lt_one
theorem strip_lt_bot0 {k : ℕ} (hk : 3 ≤ k) : 0 < k :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk

def stripPortVertex (k : ℕ) (hk : 3 ≤ k) (p : Fin 4) : StripVertex k :=
  match p.val with
  | 0 => topV 0 (strip_lt_top0 hk)
  | 1 => topV (k - 2) (strip_lt_top1 hk)
  | 2 => botV (k - 1) (strip_lt_bot1 hk)
  | _ => botV 0 (strip_lt_bot0 hk)

def stripPortDeg (k : ℕ) (hk : 3 ≤ k) (s : BoundaryState) (v : StripVertex k) : ℕ :=
  (if portActive s 0 ∧ v = stripPortVertex k hk 0 then 1 else 0) +
  (if portActive s 1 ∧ v = stripPortVertex k hk 1 then 1 else 0) +
  (if portActive s 2 ∧ v = stripPortVertex k hk 2 then 1 else 0) +
  (if portActive s 3 ∧ v = stripPortVertex k hk 3 then 1 else 0)

def IsValidOpenTour (k : ℕ) (hk : 3 ≤ k) (s : BoundaryState)
    (E : Finset (Sym2 (StripVertex k))) : Prop :=
  (∀ e ∈ E, e ∈ (antiprismStrip k hk).edgeFinset) ∧
  (∀ v : StripVertex k,
    edgeDeg E v + stripPortDeg k hk s v = 2 ∨
    edgeDeg E v + stripPortDeg k hk s v = 4) ∧
  match s with
  | .P1 =>
      EdgeReach E (stripPortVertex k hk 0) (stripPortVertex k hk 1) ∧
      EdgeReach E (stripPortVertex k hk 3) (stripPortVertex k hk 2) ∧
      ¬ EdgeReach E (stripPortVertex k hk 0) (stripPortVertex k hk 3) ∧
      ∀ v : StripVertex k,
        EdgeReach E v (stripPortVertex k hk 0) ∨ EdgeReach E v (stripPortVertex k hk 3)
  | .P2 =>
      EdgeReach E (stripPortVertex k hk 0) (stripPortVertex k hk 3) ∧
      EdgeReach E (stripPortVertex k hk 1) (stripPortVertex k hk 2) ∧
      ¬ EdgeReach E (stripPortVertex k hk 0) (stripPortVertex k hk 1) ∧
      ∀ v : StripVertex k,
        EdgeReach E v (stripPortVertex k hk 0) ∨ EdgeReach E v (stripPortVertex k hk 1)
  | _ => ∀ u v : StripVertex k, EdgeReach E u v

def stripStateMass {k : ℕ}
    (dist : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ)) (s : BoundaryState) : ℚ :=
  ((dist.filter fun t => t.1 == s).map fun t => t.2.2).sum

def stripEdgeLoad {k : ℕ}
    (dist : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ))
    (e : Sym2 (StripVertex k)) : ℚ :=
  ((dist.filter fun t => decide (e ∈ t.2.1)).map fun t => t.2.2).sum

private def bsEquiv : BoundaryState ≃ TSP.Wave17.BoundaryState where
  toFun
    | .s12 => .s12 | .s23 => .s23 | .s34 => .s34 | .s14 => .s14
    | .s13 => .s13 | .s24 => .s24 | .J => .J | .P1 => .P1 | .P2 => .P2
  invFun
    | .s12 => .s12 | .s23 => .s23 | .s34 => .s34 | .s14 => .s14
    | .s13 => .s13 | .s24 => .s24 | .J => .J | .P1 => .P1 | .P2 => .P2
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun s => by cases s <;> rfl

private lemma edgeFinset_eq (k : ℕ) (hk : 3 ≤ k) :
    (antiprismStrip k hk).edgeFinset = (TSP.Wave17.antiprismStrip k hk).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset]
    cases u <;> cases v <;> rfl

private lemma portActive_eq (s : BoundaryState) (i : Fin 4) :
    portActive s i = TSP.Wave17.portActive (bsEquiv s) i := by
  cases s <;> fin_cases i <;> rfl

private lemma stripPortDeg_eq (k : ℕ) (hk : 3 ≤ k) (s : BoundaryState) (v : StripVertex k) :
    stripPortDeg k hk s v = TSP.Wave17.stripPortDeg k hk (bsEquiv s) v := by
  unfold stripPortDeg TSP.Wave17.stripPortDeg
  simp only [portActive_eq]
  rfl

private lemma isValidOpenTour_iff (k : ℕ) (hk : 3 ≤ k) (s : BoundaryState)
    (E : Finset (Sym2 (StripVertex k))) :
    IsValidOpenTour k hk s E ↔ TSP.Wave17.IsValidOpenTour k hk (bsEquiv s) E := by
  unfold IsValidOpenTour TSP.Wave17.IsValidOpenTour
  rw [edgeFinset_eq]
  simp only [stripPortDeg_eq]
  cases s <;> rfl

theorem antiprism_P1_half (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length = 2 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .P1 t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 1 / 2) := by
  obtain ⟨tours, hlen, hval, hsum, hload⟩ := TSP.Wave17.antiprism_P1_half k hk
  refine ⟨tours, hlen, fun t ht => ?_, hsum, fun e he => ?_⟩
  · exact ⟨(hval t ht).1, (isValidOpenTour_iff k hk .P1 t.1).mpr (hval t ht).2⟩
  · rw [edgeFinset_eq] at he; exact hload e he

theorem antiprism_J_exact_half (k : ℕ) (hk : 3 ≤ k) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length = 4 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk .J t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e = 1 / 2) := by
  obtain ⟨tours, hlen, hval, hsum, hload⟩ := TSP.Wave17.antiprism_J_exact_half k hk
  refine ⟨tours, hlen, fun t ht => ?_, hsum, fun e he => ?_⟩
  · exact ⟨(hval t ht).1, (isValidOpenTour_iff k hk .J t.1).mpr (hval t ht).2⟩
  · rw [edgeFinset_eq] at he; exact hload e he

theorem antiprism_full_simplex (k : ℕ) (hk : 3 ≤ k) (s : BoundaryState) :
    ∃ tours : List (Finset (Sym2 (StripVertex k)) × ℚ),
      tours.length ≤ 4 ∧
      (∀ t ∈ tours, 0 ≤ t.2 ∧ IsValidOpenTour k hk s t.1) ∧
      (tours.map Prod.snd).sum = 1 ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, edgeLoad tours e ≤ 2 / 3) := by
  obtain ⟨tours, hlen, hval, hsum, hload⟩ := TSP.Wave17.antiprism_full_simplex k hk (bsEquiv s)
  refine ⟨tours, hlen, fun t ht => ?_, hsum, fun e he => ?_⟩
  · exact ⟨(hval t ht).1, (isValidOpenTour_iff k hk s t.1).mpr (hval t ht).2⟩
  · rw [edgeFinset_eq] at he; exact hload e he

theorem antiprism_full_simplex_convex (k : ℕ) (hk : 3 ≤ k)
    (μ : BoundaryState → ℚ) (hμ : IsProbLaw μ) :
    ∃ dist : List (BoundaryState × Finset (Sym2 (StripVertex k)) × ℚ),
      (∀ t ∈ dist, 0 ≤ t.2.2 ∧ IsValidOpenTour k hk t.1 t.2.1) ∧
      (∀ s : BoundaryState, stripStateMass dist s = μ s) ∧
      (∀ e ∈ (antiprismStrip k hk).edgeFinset, stripEdgeLoad dist e ≤ 2 / 3) := by
  have hμ' : TSP.Wave17.IsProbLaw (fun s => μ (bsEquiv.symm s)) :=
    ⟨fun _ => hμ.1 _, (Equiv.sum_comp bsEquiv.symm μ).trans hμ.2⟩
  obtain ⟨dist, hval, hmass, hload⟩ :=
    TSP.Wave17.antiprism_full_simplex_convex k hk (fun s => μ (bsEquiv.symm s)) hμ'
  refine ⟨dist.map (fun t => (bsEquiv.symm t.1, t.2.1, t.2.2)), ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t', ht', rfl⟩
    refine ⟨(hval t' ht').1, (isValidOpenTour_iff k hk _ _).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply] using (hval t' ht').2
  · intro s
    have h1 : stripStateMass (dist.map fun t => (bsEquiv.symm t.1, t.2.1, t.2.2)) s =
        TSP.Wave17.stripStateMass dist (bsEquiv s) := by
      unfold stripStateMass TSP.Wave17.stripStateMass
      rw [List.filter_map, List.map_map]
      congr 1; congr 1
      apply List.filter_congr
      intro t _
      simp only [Function.comp_def]
      cases t.1 <;> cases s <;> rfl
    rw [h1, hmass (bsEquiv s), Equiv.symm_apply_apply]
  · intro e he
    rw [edgeFinset_eq] at he
    have h1 : stripEdgeLoad (dist.map fun t => (bsEquiv.symm t.1, t.2.1, t.2.2)) e =
        TSP.Wave17.stripEdgeLoad dist e := by
      unfold stripEdgeLoad TSP.Wave17.stripEdgeLoad
      rw [List.filter_map, List.map_map]
      rfl
    rw [h1]
    exact hload e he

/-! ## 2. Series-Parallel Closing Law (`G_p` Simplex and All-`k` Chain Closure) -/

inductive UniformState : Type
  | Eq1 | Eq2 | Deq | Dx | h1 | h2 | J | RJ | EJ
  deriving DecidableEq, Repr

instance : Fintype UniformState where
  elems := {.Eq1, .Eq2, .Deq, .Dx, .h1, .h2, .J, .RJ, .EJ}
  complete := fun x => by cases x <;> decide

def portMonoE1R1 (μ : UniformState → ℚ) : ℚ := μ .Eq1 + μ .Deq + μ .h1
def portMonoE1R2 (μ : UniformState → ℚ) : ℚ := μ .Eq2 + μ .Dx  + μ .h1
def portMonoE2R1 (μ : UniformState → ℚ) : ℚ := μ .Eq1 + μ .Dx  + μ .h2
def portMonoE2R2 (μ : UniformState → ℚ) : ℚ := μ .Eq2 + μ .Deq + μ .h2

def InGp (μ : UniformState → ℚ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧
  ∑ s, μ s = 1 ∧
  μ .J = 0 ∧
  μ .EJ = 0 ∧
  μ .Eq1 + μ .Eq2 = μ .h1 + μ .h2 ∧
  μ .Eq1 + μ .Eq2 + μ .Deq + μ .Dx = 2 / 3 ∧
  1 / 3 ≤ portMonoE1R1 μ ∧
  1 / 3 ≤ portMonoE1R2 μ ∧
  1 / 3 ≤ portMonoE2R1 μ ∧
  1 / 3 ≤ portMonoE2R2 μ

def nuClosing : UniformState → ℚ
  | .Eq1 => 1 / 3
  | .Eq2 => 1 / 3
  | .RJ  => 1 / 3
  | _    => 0

def gpVertex (i : Fin 5) (s : UniformState) : ℚ :=
  match i.val, s with
  | 0, .Deq => 1 / 3 | 0, .Dx  => 1 / 3 | 0, .RJ => 1 / 3
  | 1, .Eq1 => 1 / 3 | 1, .Deq => 1 / 3 | 1, .h1 => 1 / 3
  | 2, .Eq2 => 1 / 3 | 2, .Dx  => 1 / 3 | 2, .h1 => 1 / 3
  | 3, .Eq1 => 1 / 3 | 3, .Dx  => 1 / 3 | 3, .h2 => 1 / 3
  | 4, .Eq2 => 1 / 3 | 4, .Deq => 1 / 3 | 4, .h2 => 1 / 3
  | _, _ => 0

inductive ChainOutcome (k : ℕ) : Type
  | RD : (Fin (k + 1) → Bool) → ChainOutcome k
  | RR : Fin (k + 1) → ChainOutcome k

def outcomeParentState {k : ℕ} : ChainOutcome k → UniformState
  | .RD y =>
    match y 0, y (Fin.last k) with
    | true,  true  => .Eq1
    | false, false => .Eq2
    | true,  false => .Deq
    | false, true  => .Dx
  | .RR p =>
    if p.val = 0 then .h1
    else if p.val = k then .h2
    else .RJ

def outcomeChildState {k : ℕ} (i : Fin k) : ChainOutcome k → UniformState
  | .RD y =>
    match y i.castSucc, y i.succ with
    | true,  false => .Deq
    | false, true  => .Dx
    | true,  true  => .h1
    | false, false => .h2
  | .RR p =>
    if p = i.castSucc then .Eq1
    else if p = i.succ then .Eq2
    else .RJ

theorem outcomeInteriorMono_lt {k : ℕ} (j : Fin (k - 1)) : j.val + 1 < k + 1 :=
  Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le k 1))

def outcomeInteriorMono {k : ℕ} (j : Fin (k - 1)) (r : Bool) : ChainOutcome k → Bool
  | .RD y => decide (y ⟨j.val + 1, outcomeInteriorMono_lt j⟩ = r)
  | .RR p => decide (p.val = j.val + 1)

def outcomeMass {k : ℕ} (Ω : List (ℚ × ChainOutcome k)) (pred : ChainOutcome k → Bool) : ℚ :=
  ((Ω.filter fun x => pred x.2).map Prod.fst).sum

def parentLaw {k : ℕ} (Ω : List (ℚ × ChainOutcome k)) (s : UniformState) : ℚ :=
  outcomeMass Ω fun o => decide (outcomeParentState o = s)

def childLaw {k : ℕ} (Ω : List (ℚ × ChainOutcome k)) (i : Fin k) (s : UniformState) : ℚ :=
  outcomeMass Ω fun o => decide (outcomeChildState i o = s)

def interiorAngleMono {k : ℕ} (Ω : List (ℚ × ChainOutcome k)) (j : Fin (k - 1)) (r : Bool) : ℚ :=
  outcomeMass Ω (outcomeInteriorMono j r)

private def usEquiv : UniformState ≃ TSP.Wave20.UniformState where
  toFun
    | .Eq1 => .Eq1 | .Eq2 => .Eq2 | .Deq => .Deq | .Dx => .Dx
    | .h1 => .h1 | .h2 => .h2 | .J => .J | .RJ => .RJ | .EJ => .EJ
  invFun
    | .Eq1 => .Eq1 | .Eq2 => .Eq2 | .Deq => .Deq | .Dx => .Dx
    | .h1 => .h1 | .h2 => .h2 | .J => .J | .RJ => .RJ | .EJ => .EJ
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun s => by cases s <;> rfl

private def coFromTSP {k : ℕ} : TSP.Wave20.ChainOutcome k → ChainOutcome k
  | .RD y => .RD y
  | .RR p => .RR p

private lemma inGp_iff (μ : UniformState → ℚ) :
    InGp μ ↔ TSP.Wave20.InGp (fun s => μ (usEquiv.symm s)) := by
  have hsum : ∑ s : TSP.Wave20.UniformState, μ (usEquiv.symm s) = ∑ s : UniformState, μ s :=
    Equiv.sum_comp usEquiv.symm μ
  unfold InGp TSP.Wave20.InGp portMonoE1R1 portMonoE1R2 portMonoE2R1 portMonoE2R2
    TSP.Wave20.portMonoE1R1 TSP.Wave20.portMonoE1R2 TSP.Wave20.portMonoE2R1 TSP.Wave20.portMonoE2R2
  rw [hsum]
  constructor
  · rintro ⟨hnn, hs, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨fun s => hnn _, hs, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨hnn, hs, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨fun s => by simpa using hnn (usEquiv s), hs, h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma gpVertex_eq (i : Fin 5) (s : UniformState) :
    gpVertex i s = TSP.Wave20.gpVertex i (usEquiv s) := by
  fin_cases i <;> cases s <;> rfl

theorem inGp_iff_convexHull_fiveVertices (μ : UniformState → ℚ) :
    InGp μ ↔
      ∃ w : Fin 5 → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i : Fin 5, w i = 1 ∧
        ∀ s : UniformState, μ s = ∑ i : Fin 5, w i * gpVertex i s := by
  rw [inGp_iff, TSP.Wave20.inGp_iff_convexHull_fiveVertices]
  constructor
  · rintro ⟨w, hnn, hsum, hrep⟩
    refine ⟨w, hnn, hsum, fun s => ?_⟩
    simpa only [Equiv.symm_apply_apply, gpVertex_eq] using hrep (usEquiv s)
  · rintro ⟨w, hnn, hsum, hrep⟩
    refine ⟨w, hnn, hsum, fun s => ?_⟩
    have := hrep (usEquiv.symm s)
    simpa only [gpVertex_eq, Equiv.apply_symm_apply] using this

theorem sp_closing_law_chain_closure {k : ℕ} (hk : 2 ≤ k)
    (μ : UniformState → ℚ) (hμ : InGp μ ∨ μ = nuClosing)
    (w : Fin (k - 1) → ℚ) (hw : ∀ j, 0 ≤ w j) (hwsum : ∑ j : Fin (k - 1), w j = μ .RJ) :
    ∃ Ω : List (ℚ × ChainOutcome k),
      (∀ x ∈ Ω, 0 ≤ x.1) ∧
      (∀ s : UniformState, parentLaw Ω s = μ s) ∧
      (∀ i : Fin k, InGp (childLaw Ω i)) ∧
      (∀ j : Fin (k - 1), ∀ r : Bool, interiorAngleMono Ω j r = 1 / 3 + w j) := by
  have hμ' : TSP.Wave20.InGp (fun s => μ (usEquiv.symm s)) ∨
      (fun s => μ (usEquiv.symm s)) = TSP.Wave20.nuClosing := by
    rcases hμ with hgp | rfl
    · exact Or.inl ((inGp_iff μ).mp hgp)
    · right; funext s; cases s <;> rfl
  obtain ⟨Ω, hnn, hpar, hch, hint⟩ :=
    TSP.Wave20.sp_closing_law_chain_closure hk (fun s => μ (usEquiv.symm s)) hμ' w hw hwsum
  let Ω' : List (ℚ × ChainOutcome k) := Ω.map fun x => (x.1, coFromTSP x.2)
  have hpar_eq : ∀ s : UniformState, parentLaw Ω' s = TSP.Wave20.parentLaw Ω (usEquiv s) := by
    intro s
    unfold parentLaw TSP.Wave20.parentLaw outcomeMass TSP.Wave20.outcomeMass Ω'
    rw [List.filter_map, List.map_map]
    congr 1; congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp_def]
    rcases x with ⟨q, o⟩
    cases o with
    | RD y =>
      dsimp only [coFromTSP, outcomeParentState, TSP.Wave20.outcomeParentState]
      have hmatch : ∀ b1 b2 : Bool,
          decide ((match b1, b2 with
            | true, true => UniformState.Eq1 | false, false => .Eq2
            | true, false => .Deq | false, true => .Dx) = s) =
          decide ((match b1, b2 with
            | true, true => TSP.Wave20.UniformState.Eq1 | false, false => .Eq2
            | true, false => .Deq | false, true => .Dx) = usEquiv s) :=
        fun b1 b2 => by cases b1 <;> cases b2 <;> cases s <;> rfl
      exact hmatch (y 0) (y (Fin.last k))
    | RR p =>
      dsimp only [coFromTSP, outcomeParentState, TSP.Wave20.outcomeParentState]
      split_ifs <;> cases s <;> rfl
  have hch_eq : ∀ i s, childLaw Ω' i s = TSP.Wave20.childLaw Ω i (usEquiv s) := by
    intro i s
    unfold childLaw TSP.Wave20.childLaw outcomeMass TSP.Wave20.outcomeMass Ω'
    rw [List.filter_map, List.map_map]
    congr 1; congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp_def]
    rcases x with ⟨q, o⟩
    cases o with
    | RD y =>
      dsimp only [coFromTSP, outcomeChildState, TSP.Wave20.outcomeChildState]
      have hmatch : ∀ b1 b2 : Bool,
          decide ((match b1, b2 with
            | true, false => UniformState.Deq | false, true => .Dx
            | true, true => .h1 | false, false => .h2) = s) =
          decide ((match b1, b2 with
            | true, false => TSP.Wave20.UniformState.Deq | false, true => .Dx
            | true, true => .h1 | false, false => .h2) = usEquiv s) :=
        fun b1 b2 => by cases b1 <;> cases b2 <;> cases s <;> rfl
      exact hmatch (y i.castSucc) (y i.succ)
    | RR p =>
      dsimp only [coFromTSP, outcomeChildState, TSP.Wave20.outcomeChildState]
      split_ifs <;> cases s <;> rfl
  have hint_eq : ∀ j r, interiorAngleMono Ω' j r = TSP.Wave20.interiorAngleMono Ω j r := by
    intro j r
    unfold interiorAngleMono TSP.Wave20.interiorAngleMono outcomeMass TSP.Wave20.outcomeMass Ω'
    rw [List.filter_map, List.map_map]
    congr 1; congr 1
    apply List.filter_congr
    intro x _
    rcases x with ⟨q, o⟩
    cases o <;> rfl
  refine ⟨Ω', ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨x', hx', rfl⟩
    exact hnn x' hx'
  · intro s
    rw [hpar_eq, hpar (usEquiv s), Equiv.symm_apply_apply]
  · intro i
    rw [inGp_iff]
    have hfun : (fun s => childLaw Ω' i (usEquiv.symm s)) = TSP.Wave20.childLaw Ω i := by
      funext s; rw [hch_eq, Equiv.apply_symm_apply]
    rw [hfun]
    exact hch i
  · intro j r
    rw [hint_eq]
    exact hint j r

end PalomarAntiprism
