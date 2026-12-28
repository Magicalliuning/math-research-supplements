import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RayRows

-- C is a signed edge/triangle incidence matrix. No rank hypothesis.
theorem pair {E T : Type} [Fintype E] [Fintype T]
    (C : E → T → ℝ) (b p : E → ℝ) (y : T → ℝ)
    (hC : ∀ e, ∑ t, C e t * y t = b e) :
    ∑ t, (∑ e, p e * C e t) * y t = ∑ e, p e * b e := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hC]

theorem upper {E T : Type} [Fintype E] [Fintype T]
    (C : E → T → ℝ) (b p : E → ℝ) (y d : T → ℝ)
    (hC : ∀ e, ∑ t, C e t * y t = b e)
    (hy : ∀ t, 0 ≤ y t)
    (hp : ∀ t, d t ≤ ∑ e, p e * C e t) :
    ∑ t, d t * y t ≤ ∑ e, p e * b e := by
  rw [← pair C b p y hC]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hp i) (hy i))

theorem charge {E T : Type} [Fintype E] [Fintype T]
    (C : E → T → ℝ) (b p : E → ℝ) (y d c : T → ℝ) (β : ℝ)
    (hC : ∀ e, ∑ t, C e t * y t = b e)
    (hy : ∀ t, 0 ≤ y t)
    (hp : ∀ t, (∑ e, p e * C e t) + β * d t ≤ c t * d t) :
    (∑ e, p e * b e) + β * (∑ t, d t * y t) ≤ ∑ t, c t * d t * y t := by
  rw [← pair C b p y hC, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hp i) (hy i)

-- The normalized radial derivative of each triangle is its endpoint cost.
theorem radial (s a b c d : ℝ) :
    d*(1+s*a)*(1+s*b)*(1+s*c) =
      d+s*d*(a+b+c)+s^2*d*(a*b+a*c+b*c+s*a*b*c) := by ring

-- A deficit of size η forces the scalar price to exceed any proposed bound
-- as soon as the loss of mass is small enough.
theorem price {L M β B A : ℝ}
    (h : M + β*(1-A) ≥ L) (hle : A ≤ 1) (hclose : B*(1-A) < L-M) :
    B < β := by
  by_contra! he
  linarith only [h, hclose, mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hle)]

-- Common all-apex cancellation for the four modified vertical rectangles.
theorem tilt (u v : ℝ) :
    (1/2)*4*(1-v) - (3-u+v) + 4*(1+v) - (3+u+v) = 0 := by ring

-- Four oriented horizontal half-space areas for an arbitrary apex
-- and a projected side.  Vertical length is one.
theorem slot (x y w u v a b c d : ℝ) :
    (x*((a-u)*(d-v)-(b-v)*(c-u)) -
      (a-u)*((x+1)*(d-v)-(b-v)*(y-w)) +
      (b-v)*((x+1)*(c-u)-(a-u)*(y-w))) =
    -((a-u)*(d-v)-(b-v)*(c-u)) := by ring

theorem numbers :
    let q : ℚ := 1/4
    let q' : ℚ := 3/13
    let top : ℚ := 7/5
    let sides : ℚ := (3*4+2*3+2*3)/20
    let trueMax := top*(1-2*q)+sides*q
    let fake := trueMax + q*4/40
    let high := top*(1-2*q')+sides*q'
    let low := (6/5)*(1-2*q')+sides*q'
    trueMax = 1 ∧ fake = 41/40 ∧ fake > 51/50 ∧
    (999/1000)*fake > 51/50 ∧
    high = 67/65 ∧ low = 12/13 ∧ high > 51/50 ∧ low < 51/50 ∧
    ((1/2-1/12)/(1+1/3) : ℚ) = 5/16 ∧
    ((1/2-(4/3)^2/12)/(1+(4/3)/3) : ℚ) = 19/78 := by decide +kernel

-- With positive first coordinates, radial projection preserves determinant sign.
theorem perspective (h k l u v p q a b : ℝ) :
    h*(k*p*(l*b)-k*q*(l*a)) -
      h*u*(k*(l*b)-k*q*l)+h*v*(k*(l*a)-k*p*l) =
      h*k*l*((p-u)*(b-v)-(q-v)*(a-u)) := by ring

theorem recoverTransverse {a ε m : ℝ} (he : 0 < ε) (h : a + ε*m ≤ a)
    (k : a - ε*m ≤ a) : m = 0 := by
  exact (mul_eq_zero.mp (show ε*m = 0 by linarith)).resolve_left he.ne'

-- The six projected positions before the common scaling.
def xy : Nat → Int × Int
 | 0 => (-2,1)
 | 1 => (2,1)
 | 2 => (3,0)
 | 3 => (2,-1)
 | 4 => (-2,-1)
 | _ => (-3,0)
def dbl (i : Nat) (p : Int × Int) :=
  let a := xy i
  let b := xy ((i+1)%6)
  (p.1-a.1)*(b.2-a.2) - (p.2-a.2)*(b.1-a.1)
def strictSide (i : Nat) :=
  (List.range 6).all (fun j =>
    decide (j=i ∨ j=(i+1)%6 ∨ 0 < dbl i (xy j)))

-- Axial shear v/16, transverse scale 1/8. x is in {0,1} before centering.
def checkAt (r g : ℚ) (i : Nat) :=
  let u : ℚ := (xy i).1
  let v : ℚ := (xy i).2
  let b : ℚ := -g+v/16
  let z := (u^2+v^2)/64
  decide (b^2+z < (r+g)^2 ∧ (b+1)^2+z < (r+g)^2 ∧
    (i=2 ∨ i=5 → b^2+z < -(r+g)*b))
theorem exampleData :
    (List.range 6).all strictSide = true ∧
    (List.range 6).map (fun i => dbl i (0,0)) = [4,3,3,4,3,3] ∧
    (List.range 6).map (fun i => dbl 0 (xy i)) = [0,0,4,8,8,4] ∧
    (List.range 6).all (checkAt 1 (5/16)) = true ∧
    (List.range 6).all (checkAt (4/3) (19/78)) = true := by decide +kernel

#print axioms perspective
#print axioms recoverTransverse
#print axioms exampleData
#print axioms pair
#print axioms upper
#print axioms charge
#print axioms radial
#print axioms price
#print axioms tilt
#print axioms slot
#print axioms numbers
end RayRows
