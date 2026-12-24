module
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace TSP

structure Rates (n : ℝ) where
  r : ℝ
  m : ℝ
  p : ℝ
  s : ℝ
  size : 5 ≤ n
  rem : 0 ≤ r ∧ r ≤ 1
  pairs : 2*m = n-r
  matchRate : 2*n*p = m
  treeRate : (3*n+r)*s = n+r-2

namespace Rates
variable {n : ℝ} (z : Rates n)
def ofNat (N : ℕ) (h : 5 ≤ N) : Rates N where
  r := ↑(N%2)
  m := ↑(N/2)
  p := ↑(N/2) / (2*(N:ℝ))
  s := ((N:ℝ)+↑(N%2)-2)/(3*(N:ℝ)+↑(N%2))
  size := by exact_mod_cast h
  rem := ⟨by positivity, by exact_mod_cast (show N%2 ≤ 1 by omega)⟩
  pairs := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast (show 2*(N/2)+N%2=N by omega)
  matchRate := by have : 0 < N := by omega
                  field_simp
  treeRate := by have : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
                 field_simp

def d := 1-3*z.s

theorem prob : 0 ≤ z.p ∧ 4*z.p ≤ 1 := by
  have hn : 0 < n := by linarith [z.size]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith [z.matchRate,z.pairs,z.rem.2,z.size]
  · apply le_of_mul_le_mul_left _ hn
    linarith [z.matchRate,z.pairs,z.rem.1]

theorem range_s : 0 ≤ z.s ∧ z.s ≤ 1/3 ∧ z.r ≤ 4*z.s := by
  have hn : 0 < 3*n+z.r := by linarith [z.size,z.rem.1]
  refine ⟨le_of_mul_le_mul_left ?_ hn, le_of_mul_le_mul_left ?_ hn,
    le_of_mul_le_mul_left ?_ hn⟩
  · linarith [z.treeRate,z.size,z.rem.1]
  · linarith [z.treeRate,z.rem.2]
  · nlinarith [z.treeRate,z.size,z.rem.1,z.rem.2,
      mul_nonneg (show 0 ≤ n-5 by linarith [z.size]) (sub_nonneg.mpr z.rem.2)]

theorem deficit : 0 ≤ z.d ∧ z.d ≤ 2/n := by
  unfold d
  have hn : 0 < n := by linarith [z.size]
  constructor
  · linarith [z.range_s.2.1]
  · rw [le_div_iff₀ hn]
    nlinarith [z.treeRate,z.rem.1,z.range_s.2.1]

theorem total : 2*n*z.s + (1-z.s)*z.m = n-1 := by
  linear_combination (1-z.s)/2 * z.pairs + 1/2 * z.treeRate

theorem treeMarginal : z.s + (1-z.s)*z.p = (n-1)/(2*n) := by
  have hn : 0 < n := by linarith [z.size]
  rw [eq_div_iff (by positivity)]
  linear_combination z.total + (1-z.s)*z.matchRate

theorem miss : 1-4*z.p = z.r/n := by
  rw [eq_div_iff (by linarith [z.size])]
  linarith [z.pairs,z.matchRate]

def charge := 1/3*(1-(15/64-2*z.d))

theorem ledger :
    z.s + (1-z.s)*z.p + (1/6 + z.charge*z.p + 1/12*((1-4*z.p)+(1-4*z.p))) ≤
      (187/128)/2 := by
  have hn : 0 < n := by linarith [z.size]
  have h₁ : z.d*z.p ≤ (2/n)*(1/4) :=
    mul_le_mul z.deficit.2 (by linarith [z.prob.2]) z.prob.1 (by positivity)
  have h₂ : 1-4*z.p ≤ 1/n := by rw [z.miss]; gcongr; exact z.rem.2
  rw [z.treeMarginal]
  have h₃ : (n-1)/(2*n) = 1/2 - (1/n)/2 := by field_simp
  rw [show 2/n = 2*(1/n) by ring] at h₁
  unfold charge
  linarith [show 0 < 1/n by positivity]

end Rates
end TSP
