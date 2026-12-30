import Mathlib
namespace DirectTransfer

theorem column_complete (X Y r V D E F A C B W BD JBJ AB AC BC AW DE t : ℝ)
    (hX : X=A+C+E+F) (hD : 2*D=A+C+2*AC)
    (hv : V=Y+t^2*X-2*t*r -
      ((B+W+2*BD)/2 - t*(AB+BC+AW) + t^2*D +
       (B+W-2*JBJ)/2 - DE + t^2*E)) :
    let m := (2-t-t^2)/4
    X+Y-2*t*r-m*(A+B+2*AB) =
      V+(1-t^2)*F + (E-DE+t^2*(B+W-2*JBJ)/2) +
      (m+t/2)*(A+B-2*AB)+(1-t^2/2)*(C+W)+t*(AC-BC-AW+BD)-
      (t*(1-t)*AC-(1-t)*BD+(1-t^2)*JBJ) := by
  dsimp
  rw [hv,hX]
  linear_combination (t^2 / 2) * hD

theorem lower_identity (t a c w : ℝ) :
    let m := (2-t-t^2)/4
    (m+t/2)*a^2+(1-t^2/2)*(c^2+w^2)+t*a*(c-w)-t*c*w =
    (a/2+t*(c-w))^2 + (m+t/2-1/4)*a^2 +
      (1-t^2/2-t/2)*(c+w)^2/2 +
      (1-t^2/2+t/2-2*t^2)*(c-w)^2/2 := by
  dsimp
  ring

theorem lower (t a c w : ℝ) (hl : 48/125 ≤ t) (hu : t ≤ 77/200) :
    let m := (2-t-t^2)/4
    3/10*a^2+7/10*(c^2+w^2) ≤
      (m+t/2)*a^2+(1-t^2/2)*(c^2+w^2)+t*a*(c-w)-t*c*w := by
  dsimp
  rw [lower_identity]
  have ha : 0 ≤ (2-t-t^2)/4+t/2-1/4-3/10 := by nlinarith
  have hp : 0 ≤ 1-t^2/2-t/2-7/10 := by nlinarith
  have hm : 0 ≤ 1-t^2/2+t/2-2*t^2-7/10 := by nlinarith
  nlinarith only [sq_nonneg (a/2+t*(c-w)), mul_nonneg ha (sq_nonneg a),
    mul_nonneg hp (sq_nonneg (c+w)),mul_nonneg hm (sq_nonneg (c-w))]

#print axioms column_complete
#print axioms lower_identity
#print axioms lower
end DirectTransfer
