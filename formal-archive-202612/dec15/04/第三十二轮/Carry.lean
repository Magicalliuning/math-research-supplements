import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace Carry32

theorem carry_contradiction (c b : ZMod 5) (hc : c≠0)
    (h : b^2+2*c=0) (h' : 4*c=b^2) : False := by
  have he : (6:ZMod 5) = 1 := by decide
  have hz : (6:ZMod 5)*c=0 := by linear_combination h + h'
  rw [he, one_mul] at hz
  exact hc hz

theorem leading_y (D E : ZMod 5)
    (h : 2*(D+4*0*E)=0) (h' : 2*(D+4*1*E)=0) : D=0 ∧ E=0 := by
  have hd : 2*D=0 := by simpa using h
  have he : 8*E=0 := by linear_combination h' - h
  constructor
  · have hu : (3:ZMod 5)*2=1 := by decide
    calc
      D = (3*2)*D := by rw [hu, one_mul]
      _ = 0 := by rw [mul_assoc,hd,mul_zero]
  · have hu : (2:ZMod 5)*8=1 := by decide
    calc
      E = (2*8)*E := by rw [hu, one_mul]
      _ = 0 := by rw [mul_assoc,he,mul_zero]

theorem direction_y (b c d : ZMod 5) (h : b^2+2*c=0)
    (h' : b^2+2*(c+3*d)=0) : d=0 := by
  have he : (6:ZMod 5) = 1 := by decide
  have hz : (6:ZMod 5)*d=0 := by linear_combination h' - h
  simpa [he] using hz

theorem square_identity {K : Type} [CommRing K] (f g : K) :
    (f-g)^2=2*f^2+2*g^2-(f+g)^2 := by ring

theorem cube_coeff {K : Type} [CommRing K] [CharP K 5]
    (a b c d : K) (h : b^2+2*a*c=0) (k : a*d+b*c=0) :
    3*a*c=b^2 ∧ (3*a)^3*d=a*b^3 := by
  have hf : (5:K)=0 := by exact (CharP.cast_eq_zero K 5)
  have hc : 3*a*c=b^2 := by linear_combination a*c*hf - h
  have he : (27:K)*a^3*d=a*b^3 := by
    linear_combination 27*a^2*k - 9*a*b*hc - 2*a*b^3*hf
  exact ⟨hc, by linear_combination he⟩

theorem discriminant {K : Type} [CommRing K] (a b c d : K) :
    (36*a*d-4*b*c)^2-4*(12*a*c-4*b^2)*(12*b*d-4*c^2) =
    -48*(b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d) := by ring

theorem power_denominator (e d : ℕ) (hd : d≤2) (h : 3*e≤d) : e=0 := by omega

theorem signs (r t : ℕ) (h : r+t=5) (hr : 0<r) (ht : 0<t) :
    r%5≠t%5 := by omega

theorem third_roots (r s t : ℕ) (h : r+s+t=5) (hr : r%5=t%5) (hs : s%5=t%5) :
    r=5 ∨ s=5 ∨ t=5 := by omega

theorem two_classes (m a b : ℕ) (ha : a=5) (hb : b=5)
    (hc : a+b=5*m) : m=2 := by omega

theorem total : (20+40)*4*5^5=750000 := by decide
#print axioms carry_contradiction
#print axioms leading_y
#print axioms direction_y
#print axioms square_identity
#print axioms cube_coeff
#print axioms discriminant
#print axioms power_denominator
#print axioms signs
#print axioms third_roots
#print axioms two_classes
#print axioms total
end Carry32
