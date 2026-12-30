import Mathlib
namespace SignedPair
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def pl (x y : E) := (2:ℝ)⁻¹ • (x+y)
noncomputable def mi (x y : E) := (2:ℝ)⁻¹ • (x-y)

theorem walsh (a b c d e f g h : E) :
  (⟪a,e+f+g+h⟫+⟪b,e+f-g-h⟫+⟪c,e-f+g-h⟫+⟪d,e-f-g+h⟫)/4 =
   ⟪pl a d,pl e h⟫ + ⟪mi b c,mi f g⟫ + ⟪mi a d,pl f g⟫ + ⟪pl b c,mi e h⟫ := by
  simp only [pl,mi,real_inner_smul_left,real_inner_smul_right,inner_add_right,
    inner_sub_right,inner_add_left,inner_sub_left]
  ring

theorem endpoint (x y z w : E) :
   ⟪x,z⟫+⟪y,w⟫=⟪x+y,pl z w⟫+⟪x-y,mi z w⟫ := by
  simp only [pl,mi,real_inner_smul_right,inner_add_right,
    inner_sub_right,inner_add_left,inner_sub_left]
  ring

theorem same (a b c d : E) :
    (⟪a,c⟫+⟪b,d⟫)/2 = ⟪pl a b,pl c d⟫+⟪mi a b,mi c d⟫ := by
  simp only [pl,mi,real_inner_smul_left,real_inner_smul_right,inner_add_right,
    inner_sub_right,inner_add_left,inner_sub_left]
  ring

theorem opp (a b c d : E) :
    (⟪a,c⟫-⟪b,d⟫)/2 = ⟪pl a b,mi c d⟫+⟪mi a b,pl c d⟫ := by
  simp only [pl,mi,real_inner_smul_left,real_inner_smul_right,inner_add_right,
    inner_sub_right,inner_add_left,inner_sub_left]
  ring

theorem splitcol (a b : E) :
    ‖pl a b‖^2+‖mi a b‖^2 = (‖a‖^2+‖b‖^2)/2 := by
  simp only [pl,mi,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,norm_sub_sq_real]
  ring

#print axioms walsh
#print axioms endpoint
#print axioms same
#print axioms opp
#print axioms splitcol
end SignedPair
