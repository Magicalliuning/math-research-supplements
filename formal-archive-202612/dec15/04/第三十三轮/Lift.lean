import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace Lift33

theorem budget (d e j k : ℕ) (he : 0<e) (hd : e≤d) (h4 : d≤4)
    (hj : j<d) (hk : k<e) (hr : d=4 → 3≤e → j≤2) (ht : e=4 → k≤2) :
    j+k≤4 ∧ d+4*j+e+4*k<25 := by omega

theorem signs {R : Type} [CommRing R] (n m a b c d : R)
    (h : n*a=m*b) (hi : n*c=m*d) (ha : a*c=1) (hb : b*d=1) :
    n*(a^2-b^2)=0 := by
  linear_combination a*h - a*b^2*hi + n*b^2*ha - m*a*b*hb

theorem product_mod_linear {R : Type} [CommRing R] (x y z t h : R) :
    (1+h*x)*(1+h*y) - (1+h*z)*(1+h*t) =
      h*(x+y-z-t)+h^2*(x*y-z*t) := by ring

theorem fourier {R : Type} [CommRing R] (a b f : R) :
    a*b*f-a*f-b*f+f = (a-1)*(b-1)*f := by ring

theorem detect {R : Type} [CommRing R] [IsDomain R] (a b f : R)
    (ha : a≠1) (hb : b≠1) (h : a*b*f-a*f-b*f+f=0) : f=0 := by
  rw [fourier] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))

theorem allowed (p m : ℕ) (hp : 3≤p) (hm : 1≤m) :
    2*(m-1) + ((p-2)*m+1) = p*m-1 ∧ 1≤(p-2)*m+1 := by
  have hh := Nat.sub_mul p 2 m
  have hh' := Nat.mul_le_mul_right m (show 2≤p by omega)
  omega

theorem weights (a b c d e f g : ℕ)
    (h : 5*a+7*b+11*c+13*d+17*e+19*f+23*g=25) :
    (a=5 ∧ b+c+d+e+f+g=0) ∨
    (b=2 ∧ c=1 ∧ a+d+e+f+g=0) ∨
    (a=1 ∧ b=1 ∧ d=1 ∧ c+e+f+g=0) := by
  have hs : 5*(a+b+c+d+e+f+g)+2*(b+3*c+4*d+6*e+7*f+9*g)=25 := by
    rw [show 5*(a+b+c+d+e+f+g)+2*(b+3*c+4*d+6*e+7*f+9*g) =
       5*a+7*b+11*c+13*d+17*e+19*f+23*g by ring, h]
  clear h
  generalize hz : a+b+c+d+e+f+g=z at hs
  generalize hw : b+3*c+4*d+6*e+7*f+9*g=w at hs
  have ht : (z=1 ∧ w=10) ∨ (z=3 ∧ w=5) ∨ (z=5 ∧ w=0) := by omega
  clear hs
  rcases ht with h1|h3|h5
  · omega
  · have he : e+f+g=0 := by omega
    have hc : c=0 ∨ c=1 := by omega
    rcases hc with h0|h1 <;> omega
  · omega

theorem lower_weight (x y z : ℕ) (hx : 5≤x) (hy : 7≤y) (hz : 11≤z) :
    25 < (x-1)*(y-1)+(z-1) := by
  have h := Nat.mul_le_mul (show 4≤x-1 by omega) (show 6≤y-1 by omega)
  omega
#print axioms budget
#print axioms signs
#print axioms product_mod_linear
#print axioms fourier
#print axioms detect
#print axioms allowed
#print axioms weights
#print axioms lower_weight
end Lift33
