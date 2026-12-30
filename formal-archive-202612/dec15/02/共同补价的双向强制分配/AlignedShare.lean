import Mathlib
namespace AlignedShare

theorem diagonal (s t g : ℝ) (hs : 5197/1000 < s) (ht : 384/1000 < t) (ht' : t < 385/1000)
    (hg : 952/1000 < g) (hG : g < 954/1000) :
    let L := t + g/2 - 473/1000
    let A := 1/2+3*g/4
    let B := t/2 + g/4
    let C := (s-g)/2-1165/1000
    A+B-L > A ∧ (473/1000:ℝ)*(1165/1000) > (1/2+g/4)^2 ∧
    L-g/4 > 149/1000 ∧ L+g/4 > 62/100 ∧
    A+B-473/1000-(1/2+g/2) > 19/100 ∧
    A+B-473/1000+(1/2+g/2) > 2 ∧ C > 95/100 ∧
    (s-g)/4 > 1/2+g/4 := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hG) (show 0 < 954/1000 + g by linarith)]
  all_goals linarith

theorem comparisons :
    (119/1000:ℝ)^2/(19/100) < 75/1000 ∧
    (359/1000:ℝ)^2/2 < 75/1000 ∧
    (28/100:ℝ)^2/(149/1000) < 84/100 ∧
    (72/100:ℝ)^2/(62/100) < 84/100 ∧
    (75/1000:ℝ)+84/100 < 95/100 ∧
    (3*(211/100)+42/100+4*(109/100)+4*(82/100):ℝ)/2 < 8 ∧
    (4:ℝ)/(129/100-1/2) < 8 := by norm_num

theorem inverseParams (s t g : ℝ) (hs : 5197/1000 < s) (ht : t < 385/1000)
    (hg : 952/1000 < g) (hp : s*t = 2) :
    let c := s/4
    (t+g)/2*c-1/4=g*c/2 ∧ 2/g < 211/100 ∧
    ((t+g)/2)/(g*c/2) < 109/100 ∧ 1/(g*c)<82/100 ∧
    1/(1+3*g/2)<42/100 := by
  dsimp
  have hg' : 0 < g := by linarith
  have hs' : 0 < s := by linarith
  have hm := mul_lt_mul_of_pos_left hs hg'
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith
  all_goals
    apply (div_lt_iff₀ (by positivity)).2
    linarith

#print axioms diagonal
#print axioms comparisons
#print axioms inverseParams
end AlignedShare
