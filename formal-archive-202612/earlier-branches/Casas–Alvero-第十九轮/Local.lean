import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace CATernary

variable {R : Type*} [CommRing R]

def lo (e f X Y C D : R) :=
  (1-2*X)*(f*(D-Y)) + e*(C^2-2*C*D+2*X*D-X^2)

def hi (U M V N T Z : R) :=
  (1-2*M)*(N+V*Z-V*N)+(1-U)*(2*T*Z-T^2+M^2)+(2*U*M-1)*Z

theorem lower_rows (e f X Y C D l1 l2 t1 t2 : R)
    (ht2 : t2 = -D) (ht1 : t1 = -(2*C*t2+C^2))
    (hl2 : l2 = -f*(t2+Y)) (hl1 : l1 = -(2*X*l2+e*(t1+2*X*t2+X^2))) :
    l1+l2 = lo e f X Y C D := by
  rw [hl1,hl2,ht1,ht2]
  unfold lo
  ring

theorem upper_rows (U M V N T Z l1 l2 t1 t2 : R)
    (ht2 : t2 = -Z) (ht1 : t1 = -(2*T*t2+T^2))
    (hl2 : l2 = -(-N+V*(t2+N)))
    (hl1 : l1 = -(2*M*l2-M^2+U*(t1+2*M*t2+M^2))) :
    l1+l2+t1+t2 = hi U M V N T Z := by
  rw [hl1,hl2,ht1,ht2]
  unfold hi
  ring

theorem loA (Y C D : R) : lo 1 0 1 Y C D + 1 = C^2-2*C*D+2*D := by
  unfold lo
  ring

theorem loB (X C D : R) : lo 0 1 X 1 C D + 1 = 2*X+D-2*X*D := by
  unfold lo
  ring

theorem loC (f Y C : R) (hf : f*(1-Y)=0) :
    lo 1 f 1 Y C 1 - 1 = C^2-2*C := by
  unfold lo
  linear_combination -hf

theorem loD (D : R) : lo 1 1 1 1 1 D - 1 = -D := by
  unfold lo
  ring

theorem hiA (V N T : R) : hi 1 1 V N T 1 = (1-V)*(1-N) := by
  unfold hi
  ring

theorem hiB (U M : R) : hi U M 1 1 1 1 = (1-U)*(1-M)^2 := by
  unfold hi
  ring

theorem hiC (U M V N T : R) : hi U M V N T 1 + 1 =
    (1-2*M)*(V+N-V*N)+(1-U)*(2*T-T^2+M^2)+2*U*M := by
  unfold hi
  ring

theorem hiD (V N Z : R) : hi 0 0 V N 1 Z + 1 = N+Z+V*(Z-N) := by
  unfold hi
  ring

theorem same_direction (X : R) (h3 : (3:R)=0) :
    2*X+X-2*X*X = -2*X^2 := by
  linear_combination X*h3

theorem opposite_direction (V N Z : R) :
    N+Z+V*(Z-N) = (1+V)*(N+Z)-2*V*N := by ring

theorem upper_gap (h r : ℚ) (hr : 0<r) (hh : 9*r ≤ h) :
    2*(h+3*r)<3*h-r ∧ h+3*r<2*h ∧ 3*r<h := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem other_gap (h r : ℚ) (hr : 0<r) (hh : 9*r ≤ h) :
    2*(3*r)<3*h-2*r ∧ 2*r<3*r := by
  exact ⟨by linarith, by linarith⟩

#print axioms lower_rows
#print axioms upper_rows
#print axioms loA
#print axioms loB
#print axioms loC
#print axioms loD
#print axioms hiA
#print axioms hiB
#print axioms hiC
#print axioms hiD
#print axioms same_direction
#print axioms opposite_direction
#print axioms upper_gap
#print axioms other_gap
end CATernary
