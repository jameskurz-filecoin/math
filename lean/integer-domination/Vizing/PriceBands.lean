module
public import Vizing.PriceParallel
public import Vizing.PriceReturn
public import Vizing.PriceTen0
public import Vizing.PriceTen1
public import Vizing.PriceTen2
public import Vizing.PriceTen3
public import Vizing.PriceTen4
public import Vizing.PriceTen5
public import Vizing.PriceTen6
public import Vizing.PriceTen7
public import Vizing.PriceTen8
public import Vizing.PricePair0
public import Vizing.PricePair1
public import Vizing.PricePair2
public import Vizing.PricePair3

@[expose] public section
namespace Vizing
set_option maxHeartbeats 3000000

theorem parallelSquare (x u y v : ℝ) (_ : 0 ≤ u) (ux : u ≤ x) (_ : 0 ≤ v) (vy : v ≤ y)
    (yl : 0.381 < y) (yx : y ≤ x) (xh : x ≤ 0.51) : ParallelPass x u y v := by
  rcases le_total x 0.45 with a|a
  · refine ⟨0.66,0.964,0.964,0.006,0.66,0.964,0.964,0.006,0.75,0.935,0.998,500,0.75,0.935,0.998,500,?_,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact parallelFirst0 y v (by linarith) (by linarith) (by linarith)
    · exact parallelFirst0 x u (by linarith) (by linarith) (by linarith)
    · convert parallelLast0 y v (by linarith) (by linarith) (by linarith) using 1; norm_num
    · convert parallelLast0 x u (by linarith) (by linarith) (by linarith) using 1; norm_num
  rcases le_total y 0.4 with b|b
  · refine ⟨0.643,0.963,0.963,0.00315,0.627,0.917,0.922,0.015,0.7,0.93,0.998,2000,0.82,0.961,0.9995,2000,?_,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact parallelFirst1 y v (by linarith) (by linarith) (by linarith)
    · exact parallelFirst2 x u (by linarith) (by linarith) (by linarith)
    · convert parallelLast1 y v (by linarith) (by linarith) (by linarith) using 1; norm_num
    · convert parallelLast2 x u (by linarith) (by linarith) (by linarith) using 1; norm_num
  · refine ⟨0.623,0.94,0.94,0.0141,0.623,0.94,0.94,0.0141,0.8046,0.951,0.997,500,0.8046,0.951,0.997,500,?_,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
    · exact parallelFirst3 y v (by linarith) (by linarith) (by linarith)
    · exact parallelFirst3 x u (by linarith) (by linarith) (by linarith)
    · convert parallelLast3 y v (by linarith) (by linarith) (by linarith) using 1; norm_num
    · convert parallelLast3 x u (by linarith) (by linarith) (by linarith) using 1; norm_num

theorem sliverBands (x u y v : ℝ) (un : 0 ≤ u) (ux : u ≤ x) (_ : 0 ≤ v) (vy : v ≤ y)
    (yl : 0.381 < y) (yx : y ≤ x) (xl : 0.51 < x) (curve : 4*x*y ≤ x+y) :
    ThreePass x u y v := by
  have bound (a b : ℝ) (low : a ≤ y) (aa : 0.25 < a) (bb : 0.25 < b) (c : a+b ≤ 4*a*b) :
      x ≤ b := by
    by_contra! hn
    nlinarith only [curve,c,mul_pos (show 0 < 4*a-1 by linarith) (sub_pos.mpr hn),mul_nonneg (sub_nonneg.mpr low) (show 0 ≤ 4*x-1 by linarith)]
  rcases le_total y 0.395 with cap|ly0
  · have top : u ≤ 0.7271 := ux.trans (bound 0.381 _ (by linarith) (by norm_num) (by norm_num) (by norm_num))
    rcases le_total 0.721 u with bot|hi0
    · refine ⟨0.61,0.8845,0.8845,0.0085,0.718,0.885,1.111463,0.202,0.994,0.721,0.01136,0.0484,0.04,0.0001,250,0.8,0.92,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand0 y v (by linarith) cap vy
      · convert tenBand0 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand0 y v (by linarith) cap vy using 1; norm_num
    rcases le_total 0.71 u with bot|hi1
    · refine ⟨0.61,0.8845,0.8845,0.0085,0.714,0.891,1.0957,0.18,0.994,0.71,0.0107,0.0467,0.04,0.0001,250,0.8,0.92,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand0 y v (by linarith) cap vy
      · convert tenBand1 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand0 y v (by linarith) cap vy using 1; norm_num
    rcases le_total 0.68 u with bot|hi2
    · refine ⟨0.61,0.8845,0.8845,0.0085,0.708,0.904,1.06784,0.142,0.994,0.68,0.0097,0.045,0.04,0.0001,250,0.8,0.92,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand0 y v (by linarith) cap vy
      · convert tenBand2 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand0 y v (by linarith) cap vy using 1; norm_num
    rcases le_total 0.63 u with bot|hi3
    · refine ⟨0.61,0.8845,0.8845,0.0085,0.661,0.946,0.994,0,0.994,0.63,0.008,0.041,0.04,0.0001,250,0.8,0.92,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand0 y v (by linarith) cap vy
      · convert tenBand3 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand0 y v (by linarith) cap vy using 1; norm_num
    · refine ⟨0.61,0.8845,0.8845,0.0085,0.661,0.946,0.994,0,0.994,0,0.008,0.041,0.04,0.0001,250,0.8,0.92,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand0 y v (by linarith) cap vy
      · convert tenBand4 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand0 y v (by linarith) cap vy using 1; norm_num
  rcases le_total y 0.425 with cap|ly1
  · have top : u ≤ 0.682 := ux.trans (bound 0.395 _ (by linarith) (by norm_num) (by norm_num) (by norm_num))
    rcases le_total 0.65 u with bot|hi5
    · refine ⟨0.62,0.886,0.886,0.011,0.6825,0.93,1.005425,0.043,0.985,0.65,0.00727,0.039,0.04,0.0001,250,0.77,0.92,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand1 y v (by linarith) cap vy
      · convert tenBand5 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand1 y v (by linarith) cap vy using 1; norm_num
    · refine ⟨0.62,0.886,0.886,0.011,0.658,0.938,0.985,0,0.985,0,0.0069,0.038,0.04,0.0001,250,0.77,0.92,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand1 y v (by linarith) cap vy
      · convert tenBand6 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand1 y v (by linarith) cap vy using 1; norm_num
  rcases le_total y 0.45 with cap|ly2
  · have top : u ≤ 0.61 := ux.trans (bound 0.425 _ (by linarith) (by norm_num) (by norm_num) (by norm_num))
    · refine ⟨0.62,0.89,0.89,0.013,0.648,0.922,0.96,0,0.96,0,0.005,0.032,0.04,0.0001,250,0.66,0.9,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand2 y v (by linarith) cap vy
      · convert tenBand7 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand2 y v (by linarith) cap vy using 1; norm_num
  · have cap : y ≤ 0.5 := by
      by_contra! hn
      nlinarith [mul_pos (sub_pos.mpr xl) (sub_pos.mpr hn)]
    have top : u ≤ 0.565 := ux.trans (bound 0.45 _ (by linarith) (by norm_num) (by norm_num) (by norm_num))
    · refine ⟨0.62,0.89,0.89,0.018,0.644,0.91,0.955,0,0.955,0,0.0036,0.027,0.013,0.0001,250,0.76,0.925,0.996,500,?_,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
      · exact pairBand3 y v (by linarith) cap vy
      · convert tenBand8 x u (by linarith) (by linarith) ux (by linarith) using 1; norm_num
      · convert returnBand3 y v (by linarith) cap vy using 1; norm_num
end Vizing
