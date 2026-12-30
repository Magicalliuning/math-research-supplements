import Target
import Design
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 40000
def eqPair (i j : I3) : Prop :=
  ∀ p q : Slot, ((4:ℤ) • cutTable) i j p q = (denom • goalK) i j p q
theorem pair00 : eqPair 0 0 := by unfold eqPair; decide +kernel
#print axioms pair00
theorem pair01 : eqPair 0 1 := by unfold eqPair; decide +kernel
#print axioms pair01
theorem pair02 : eqPair 0 2 := by unfold eqPair; decide +kernel
#print axioms pair02
theorem pair10 : eqPair 1 0 := by unfold eqPair; decide +kernel
#print axioms pair10
theorem pair11 : eqPair 1 1 := by unfold eqPair; decide +kernel
#print axioms pair11
theorem pair12 : eqPair 1 2 := by unfold eqPair; decide +kernel
#print axioms pair12
theorem pair20 : eqPair 2 0 := by unfold eqPair; decide +kernel
#print axioms pair20
theorem pair21 : eqPair 2 1 := by unfold eqPair; decide +kernel
#print axioms pair21
theorem pair22 : eqPair 2 2 := by unfold eqPair; decide +kernel
#print axioms pair22
theorem global_table : (4:ℤ) • cutTable = denom • goalK := by
  funext i j p q
  fin_cases i <;> fin_cases j
  · exact pair00 p q
  · exact pair01 p q
  · exact pair02 p q
  · exact pair10 p q
  · exact pair11 p q
  · exact pair12 p q
  · exact pair20 p q
  · exact pair21 p q
  · exact pair22 p q

theorem target_sep : Unif goalK := by
  intro X hx
  have e := congrArg (make X) global_table
  rw [make_smul,make_smul] at e
  apply inverse_scale (show (0:ℝ) < (denom:ℝ) by norm_num [denom])
  rw [← e]
  exact Sep.scale (by norm_num) (cut_valid X hx)
end
end Wave.Cube
#print axioms Wave.Cube.target_sep
