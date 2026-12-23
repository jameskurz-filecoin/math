module
public import Vizing.FeedbackStart2
public import Vizing.FeedbackEnd2
public import Vizing.FeedbackStart3
public import Vizing.FeedbackEnd3

@[expose] public section
namespace Vizing
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]

theorem three_of_bound550 (hg : Bound G 550) (hh : Bound H 550) :
    9 * gamma G * gamma H ≤ 10 * gamma_k (G □ H) 3 := by
  have h := feedbackBound (T := 0.9) G H hg hh (by norm_num : 0 < 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FeedbackStart3 FeedbackEnd3 (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast (show 9*(gamma G:ℝ)*gamma H ≤ 10*gamma_k (G □ H) 3 by linarith)

theorem two_of_bound380 (hg : Bound G 380) (hh : Bound H 380) :
    21 * gamma G * gamma H ≤ 25 * gamma_k (G □ H) 2 := by
  have h := feedbackBound (T := 0.84) G H hg hh (by norm_num : 0 < 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    FeedbackStart2 FeedbackEnd2 (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast (show 21*(gamma G:ℝ)*gamma H ≤ 25*gamma_k (G □ H) 2 by linarith)
end Vizing
