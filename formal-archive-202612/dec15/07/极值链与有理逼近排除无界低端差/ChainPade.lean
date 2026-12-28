import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace ChainPade

theorem budget (b c i j d : ℝ) (h : 0 < c) (k : 0 ≤ j)
    (hb : 60*b ≤ c) (p : c*i ≤ 4*b*j) (u : c*d*i ≤ 20*b*j + 2*c*i) :
    c*d*i ≤ 28*b*j ∧ (2*d+1)*i ≤ j := by
  constructor
  · linarith
  · apply le_of_mul_le_mul_left _ h
    nlinarith [mul_le_mul_of_nonneg_right hb k]

theorem charge (b i j c d : ℝ) (hc : 0<c) (hb : 0 ≤ b)
    (h : i ≤ j) (k : 20*b*j ≤ c*d*i) : b*(i+j)/c ≤ d*i/10 := by
  apply (div_le_iff₀ hc).mpr
  nlinarith [mul_le_mul_of_nonneg_left h hb]

theorem incompatible (x y e : ℝ) (a : 0 < x) (b : 20*e < x)
    (l : 8*x/5-e ≤ y) (u : y ≤ 13*x/10+e) : False := by
  linarith

variable {K : Type*} [Field K]

theorem reflection (u v d a : K) :
    (d+a-u)-(d+a-v)=-(u-v) := by ring

theorem recurrence (d a r : K) :
    (r-1-d)*(r-1-d-a)=(d-r+1)*(d-r+1+a) := by ring

theorem cross (P Q U V x : K) :
    (P-x*Q)*V-(U-x*V)*Q=P*V-U*Q := by ring

theorem adjacent (P Q U V q : K) (h : P*V-U*Q ≠ 0) :
    P-q*Q ≠ 0 ∨ U-q*V ≠ 0 := by
  by_cases a : P-q*Q=0
  · right
    intro b
    apply h
    rw [← cross P Q U V q, a, b]
    ring
  · exact Or.inl a

theorem clearValue (p q a b u v s : K) (h : p*b=a) (k : q*v=u) :
    b*v*(p-q*s)=a*v-b*u*s := by
  linear_combination v*h-b*s*k

theorem firstPair (a b c d : ℤ) :
    d*a-b*c=a*d-b*c ∧ d*b-b*d=0 := by constructor <;> ring

theorem secondPair (a b c d : ℤ) :
    -c*a+a*c=0 ∧ -c*b+a*d=a*d-b*c := by constructor <;> ring

theorem thirdCoordinate (a b c d x y : ℤ) (u : a+b+c=0)
    (v : x+y+d=0) (h : a=x) (k : b=y) : c=d := by omega

theorem extremal {ι : Type*} (s : Finset ι) (v t : ι → ℝ)
    (he : ∀ i ∈ s, v i ≤ t i) (h : ∑ i ∈ s, v i = ∑ i ∈ s, t i) :
    ∀ i ∈ s, v i = t i := by
  intro i hi
  by_contra hn
  have hg := Finset.sum_lt_sum he ⟨i,hi,lt_of_le_of_ne (he i hi) hn⟩
  exact (ne_of_lt hg) h

theorem mass (a b c v : ℝ) (h : 0 < v) (l : 3*v/4 ≤ a)
    (u : b ≤ v/8) (k : a ≤ c+b) : v/2 ≤ c := by linarith

theorem sixth (x : K) (h : x^2-x+1=0) : (x-1)^6=1 := by
  linear_combination (x^4-5*x^3+9*x^2-6*x)*h

end ChainPade
#print axioms ChainPade.budget
#print axioms ChainPade.charge
#print axioms ChainPade.incompatible
#print axioms ChainPade.reflection
#print axioms ChainPade.recurrence
#print axioms ChainPade.cross
#print axioms ChainPade.adjacent
#print axioms ChainPade.clearValue
#print axioms ChainPade.firstPair
#print axioms ChainPade.secondPair
#print axioms ChainPade.thirdCoordinate
#print axioms ChainPade.extremal
#print axioms ChainPade.mass
#print axioms ChainPade.sixth
