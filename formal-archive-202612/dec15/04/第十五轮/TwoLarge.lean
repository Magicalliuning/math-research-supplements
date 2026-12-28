import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
namespace Fives04
set_option maxHeartbeats 550000

theorem two_modes (X t S c : ℝ) (hx : 0 ≤ X)
    (ht : t ≤ 2) (h : t*X=8+4*S+2*c) (hs : S+c= -1)
    (hc : S^2+S=1) : 13819/10000 ≤ X := by
  have hl : -(16181:ℝ)/10000 ≤ S := by
    by_contra! hn
    nlinarith
  nlinarith

theorem three_modes (Y : ℝ) (hy : 0 ≤ Y) (he : 12 ≤ 5*Y^2) :
    15491/10000 ≤ Y := by nlinarith

theorem coefficient_range (X Y H D : ℝ)
    (hx : 13819/10000 ≤ X) (hy : 15491/10000 ≤ Y)
    (hh : 3*H=5*(X+Y)-2*Real.sqrt 26) (hd : D=Y-X) :
    2206/1000 ≤ H^2 ∧ (9/4 ≤ H^2 ∨ 24/1000 ≤ D^2) := by
  have hr : Real.sqrt 26 < 50991/10000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 26 by norm_num)]
  have ha : 14856/10000 ≤ H := by linarith
  constructor
  · nlinarith
  · by_cases h : H < 3/2
    · right
      have hz : 158/1000 ≤ D := by linarith
      nlinarith
    · left
      nlinarith

theorem sign_polynomial (a b : ℝ) (ha : 2206/1000 ≤ a) (hb : 0 ≤ b)
    (hd : 9/4 ≤ a ∨ 24/1000 ≤ b) :
    0 < 81*a^2+198*a*b+185*b^2-216*a-328*b+80 := by
  rcases hd with h|h
  · nlinarith [sq_nonneg (a-9/4), mul_nonneg (show 0 ≤ a-9/4 by linarith) hb]
  · nlinarith [sq_nonneg (a-2206/1000), mul_nonneg (show 0 ≤ a-2206/1000 by linarith) hb]

theorem moment_obstruction (H D h g : ℝ)
    (ha : 2206/1000 ≤ H^2) (hd : 9/4 ≤ H^2 ∨ 24/1000 ≤ D^2)
    (hv : 3/2*h^2+2*g^2=4/5-3/10*H^2-D^2/2)
    (hl : 1/5+H^2/20-D^2/4=H*h/2+h^2-D*g) : False := by
  have hp := sign_polynomial (H^2) (D^2) ha (sq_nonneg D) hd
  have hz : 0 ≤ (3*H^2+D^2-4)/12 := by nlinarith
  have hz' : (3*H^2+D^2-4)/12 ≤ H*h/2-D*g := by nlinarith [sq_nonneg g]
  have hu := pow_le_pow_left₀ hz hz' 2
  have hc : (H*h/2-D*g)^2 ≤ (4/5-3/10*H^2-D^2/2)*(H^2/6+D^2/2) := by
    rw [← hv]
    nlinarith only [sq_nonneg (3*D*h+2*H*g)]
  linarith only [le_trans hu hc, hp]

theorem no_large_pair (X Y a b c : ℝ)
    (hx : 13819/10000 ≤ X) (hy : 15491/10000 ≤ Y)
    (hs : X+Y+a+b+c=Real.sqrt 26)
    (hn : X^2+Y^2+a^2+b^2+c^2=6)
    (he : X*Y+Y*a+a*b+b*c+c*X=5) : False := by
  let m := (a+b+c)/3
  let H := X+Y-2*m
  let D := Y-X
  let h := b-m
  let g := (a-c)/2
  have hsq : (X+Y+a+b+c)^2=26 := by
    rw [hs, Real.sq_sqrt (show (0:ℝ) ≤ 26 by norm_num)]
  have hh : 3*H=5*(X+Y)-2*Real.sqrt 26 := by
    dsimp [H,m]
    linarith
  have hr := coefficient_range X Y H D hx hy hh rfl
  apply moment_obstruction H D h g hr.1 hr.2
  · dsimp [H,D,h,g,m]
    linarith only [hn,hsq]
  · dsimp [H,D,h,g,m]
    linarith only [he,hsq]

#print axioms two_modes
#print axioms three_modes
#print axioms coefficient_range
#print axioms sign_polynomial
#print axioms moment_obstruction
#print axioms no_large_pair
end Fives04
