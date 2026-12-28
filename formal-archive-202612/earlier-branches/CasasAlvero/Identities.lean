import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Individual algebraic checks only. No statement of the full conjecture here. -/
namespace CAEight

theorem meanTest {K : Type*} [CommRing K] (h : K) :
    72 * (1 - h) + 36 * h * (h-1) - 12 * h * (h-1) * (h-2)
    + h * (h-1) * (h-2) * (h-3) * (h-4) * (h-5) =
    (h-1)^2 * (h-2)^2 * (h-3) * (h-6) := by ring

theorem meanExpansion {K : Type*} [CommRing K] (p : K) :
    -72 + 36 * (p+1) - 12 * (p+1) * (p-1)
    + (p+1) * (p-1) * (p-2) * (p-3) * (p-4) =
    10*p + p^2 * (p^3 - 9*p^2 + 25*p - 27) := by ring

theorem pentagon {K : Type*} [Field K] (m : K) (hm : m ≠ 0)
    (h : 2*m*(m-1) = 5*m^2) : 3*m+2=0 := by
  apply (mul_eq_zero.mp (show m * (3*m+2) = 0 by linear_combination -h)).resolve_left hm

theorem pentagonRange (p m : ℕ) (hm : 0 < m)
    (h : 5*m < p) : ¬ p ∣ 3*m+2 := by
  intro hd
  have hle := Nat.le_of_dvd (by omega : 0 < 3*m+2) hd
  omega

theorem qFactor {K : Type*} [CommRing K] (z r x : K) (hz : z^2 = -2) :
    x^5 + 21*x^3 + r*x^2 + (18-20*z-(1+z)*r)*x + (-40+20*z+z*r) =
    (x-1)*(x-z)*(x^3+(1+z)*x^2+(20+z)*x + r+20+20*z) := by
  linear_combination (x^3 + 19*x - 20) * hz

theorem cubicScale {K : Type*} [CommRing K] (z u : K) :
    (55*u)^3 - (1+z)*(55*u)^2 - 55*(188+z)*(55*u) - 60500*(1+z) =
    -(55^2) * (u^3 + (1+z)*u^2 + (20+z)*u + (168*u - 56*u^3) + 20 + 20*z) := by ring

theorem ratioDet {K : Type*} [CommRing K] (z : K) :
    (86-20*z)*z - (1-z)*(-40+20*z) = 40+26*z := by ring


section Elimination
variable {K : Type*} [CommRing K]

-- Cleared forms of the two equations (6), (7), before inverting 5.
theorem residualSeven (t a f : K) (hf : 7*f = -5*a) (ht : 15*t^2 + f = 0) :
    5*(21*t^2-a) = 0 := by
  linear_combination 7*ht - hf

theorem residualEight (u a r f g : K) (hf : 7*f = -5*a) (hg : 8*g = -5*r)
    (hu : -35*u^3 - 7*f*u + g = 0) : 5*(8*a*u-56*u^3-r) = 0 := by
  linear_combination 8*hu + 8*u*hf - hg

theorem residualNine (v a r q f g h : K)
    (hf : 7*f = -5*a) (hg : 8*g = -5*r) (hh : 9*h = 5*(a^2-q))
    (hv : 70*v^4 + 28*f*v^2 - 8*g*v + h = 0) :
    5*(a^2-q + 126*v^4 - 36*a*v^2 + 9*r*v) = 0 := by
  linear_combination 9*hv - 36*v^2*hf + 9*v*hg - hh

def twiceTen (w r q : K) : K :=
  252*w^5 - 2520*w^3 + 45*r*w^2 + 10*(441-q)*w

theorem residualTen (w r q g h i : K) (hg : 8*g = -5*r)
    (hh : 9*h = 5*(441-q))
    (hw : -126*w^5 + 1260*w^3 + 36*g*w^2 - 9*h*w + i = 0) :
    2*i = twiceTen w r q := by
  unfold twiceTen
  linear_combination 2*hw - 9*w^2*hg + 2*w*hh

theorem residualEleven (w y r q g h i j : K) (hg : 8*g = -5*r)
    (hh : 9*h = 5*(441-q)) (hi : 2*i = twiceTen w r q)
    (hj : 11*j = 5*(-9261 + 42*q + r^2))
    (hy : 210*y^6 - 3150*y^4 - 120*g*y^3 + 45*h*y^2 - 10*i*y + j = 0) :
    2310*y^6 - 34650*y^4 + 825*r*y^3 + 275*(441-q)*y^2
      - 55*(twiceTen w r q)*y + 5*(-9261 + 42*q + r^2) = 0 := by
  linear_combination 11*hy + 165*y^3*hg - 55*y^2*hh + 55*y*hi - hj

end Elimination

#print axioms residualSeven
#print axioms residualEight
#print axioms residualNine
#print axioms residualTen
#print axioms residualEleven
#print axioms meanTest
#print axioms meanExpansion
#print axioms pentagon
#print axioms pentagonRange
#print axioms qFactor
#print axioms cubicScale
#print axioms ratioDet

/-- Given six residue ratios, the multiplicity of the class 0 must rescale
    them to least positive residues of total p. For the three complete lists
    produced by the polynomial gcd step, the total is always at least 2p. -/
def weightTotal (p n a b c d e : ℕ) : ℕ :=
  n + (n*a)%p + (n*b)%p + (n*c)%p + (n*d)%p + (n*e)%p

theorem ratioLists :
    (∀ j : Fin 18, 38 ≤ weightTotal 19 (j.val + 1) 10 14 16 17 18) ∧
    (∀ j : Fin 72, 146 ≤ weightTotal 73 (j.val + 1) 5 34 47 64 68) ∧
    (∀ j : Fin 96, 194 ≤ weightTotal 97 (j.val + 1) 4 22 28 45 94) := by
  decide

#print axioms ratioLists

/-- The other 31 rows have value dividing 5 * 11!, so only the marked
    pattern can vanish in any characteristic p >= 13. -/
def screenValue (a b c d e : Bool) : ℤ :=
  let g2 : ℤ := if a then 1 else 0
  let g3 := if b then 2-3*g2 else 0
  let g4 := if c then 3-6*g2-4*g3 else 0
  let g5 := if d then 4-10*g2-10*g3-5*g4 else 0
  let g6 := if e then 5-15*g2-20*g3-15*g4-6*g5 else 0
  (-60 : ℤ) + 30*g2 - 10*g3 + 5*g4 - 3*g5 + 2*g6

theorem screenRows : ∀ a b c d e : Bool,
    (screenValue a b c d e ∣ (199584000 : ℤ)) ∨
    (a = true ∧ b = true ∧ c = false ∧ d = false ∧ e = true ∧
      screenValue a b c d e = 0) := by
  decide

#print axioms screenRows
end CAEight
