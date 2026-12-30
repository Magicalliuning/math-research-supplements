import ScalarPivot
import Conditioned
import Exact

/-!
An executable integer representation of linear functionals on the six
independent coordinates of a symmetric metric. The test on rank-one
metrics uses weak inequalities and has a separate zero-pivot branch.
-/

open V13.Tet V13.Orbit.Extreme
namespace V13.Orbit.Motion

abbrev Coeff := Fin 6 → ℤ

def pairI (x y : P) : Coeff :=
  ![x.x*y.x,x.y*y.y,x.z*y.z,x.x*y.y+x.y*y.x,x.x*y.z+x.z*y.x,x.y*y.z+x.z*y.y]

def identityI : Coeff := ![1,1,1,0,0,0]

def conditionedI (k : ℕ) (x y : P) : Coeff :=
  fun j => (k:ℤ)*pairI x y j+x.dot y*identityI j

def testI (m : Coeff) : Bool :=
  let a := m 0
  let b := m 1
  let c := m 2
  let d := m 3
  let e := m 4
  let f := m 5
  let X := 4*a*b-d^2
  let Y := 4*a*c-e^2
  let Z := 4*a*f-2*d*e
  decide ((0 < a ∧ 0 ≤ X ∧ 0 ≤ Y ∧ Z^2 ≤ 4*X*Y) ∨
    (a=0 ∧ d=0 ∧ e=0 ∧ 0 ≤ b ∧ 0 ≤ c ∧ f^2 ≤ 4*b*c))

noncomputable section

def linearI (m : Coeff) : Six →ₗ[ℝ] ℝ :=
  ∑ j, (m j:ℝ) • (LinearMap.proj j : Six →ₗ[ℝ] ℝ)

theorem evalI (m : Coeff) (z : Six) :
    linearI m z = ∑ j, (m j:ℝ) * z j := by
  simp only [linearI,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

theorem getI (m : Coeff) (j : Fin 6) : entry (linearI m) j = (m j:ℝ) := by
  rw [entry,evalI]
  simp [Pi.single_apply]

theorem testI_iff (m : Coeff) :
    testI m = true ↔ ∀ u : E, 0 ≤ linearI m (projCoord u) := by
  rw [← finitePSD_iff]
  simp only [finitePSD,getI,tripleTest,pairTest,testI,decide_eq_true_eq]
  norm_cast

theorem pairI_eval (x y : P) (z : Six) :
    linearI (pairI x y) z = evaluate x.vec y.vec z := by
  rw [evalI,pairSix]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (↑(x.x*y.x):ℝ)*z 0 + ((↑(x.y*y.y):ℝ)*z 1 + ((↑(x.z*y.z):ℝ)*z 2 +
    ((↑(x.x*y.y+x.y*y.x):ℝ)*z 3 + ((↑(x.x*y.z+x.z*y.x):ℝ)*z 4 +
      ((↑(x.y*y.z+x.z*y.y):ℝ)*z 5 + 0))))) =
    z 0*x.x*(y.x:ℝ) + z 1*x.y*(y.y:ℝ) + z 2*x.z*(y.z:ℝ) +
    z 3*((x.x:ℝ)*y.y+(x.y:ℝ)*y.x) + z 4*((x.x:ℝ)*y.z+(x.z:ℝ)*y.x) +
    z 5*((x.y:ℝ)*y.z+(x.z:ℝ)*y.y)
  push_cast
  ring

theorem identityI_eval (z : Six) : linearI identityI z = tr z := by
  rw [evalI]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change ((1:ℤ):ℝ)*z 0 + (((1:ℤ):ℝ)*z 1 + (((1:ℤ):ℝ)*z 2 +
    (((0:ℤ):ℝ)*z 3 + (((0:ℤ):ℝ)*z 4 + (((0:ℤ):ℝ)*z 5 + 0))))) = z 0+z 1+z 2
  norm_num
  ring

theorem conditionedI_eval (k : ℕ) (x y : P) (z : Six) :
    linearI (conditionedI k x y) z = evaluate x.vec y.vec (augment k z) := by
  change _ = evaluate x.vec y.vec ((k:ℝ) • z + tr z • eye)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eyePair,
    ← pairI_eval,← identityI_eval,← P.dot_cast,mul_comm _ (↑(x.dot y):ℝ),evalI,evalI,evalI]
  simp only [conditionedI,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,
    Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]

end
end V13.Orbit.Motion

#print axioms V13.Orbit.Motion.testI_iff
#print axioms V13.Orbit.Motion.pairI_eval
#print axioms V13.Orbit.Motion.conditionedI_eval
