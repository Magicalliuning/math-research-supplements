import BakerHeegnerStark.ClassNumberOne.Classification
import SerreUniformity.ClassReduction

namespace SerreUniformity

theorem class_input : TwoReducedForms :=
  forms_of_classification BakerHeegnerStark.classNumberOneClassification

theorem mem_cmJInvariants_of_hasComplexMultiplication :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      E.HasComplexMultiplication → E.j ∈ cmJInvariants :=
  rational_cm_of_two_forms class_input

#print axioms class_input
#print axioms mem_cmJInvariants_of_hasComplexMultiplication
end SerreUniformity
