/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SatoTateElliptic.PeriodInput
import SerreUniformity.ClassInput

/-!
This file uses Lean 4.36.0 and the D01 dependency set.
It identifies the CM hypothesis and the thirteen values by definitional
equality and applies D01's proved theorem. It does not import F387.
-/

namespace SatoTateElliptic

theorem same_period_definition (E : WeierstrassCurve ℚ) :
    PeriodCM E ↔ E.HasComplexMultiplication := Iff.rfl

theorem same_rational_list :
    SatoTateConjecture.cmJInvariants = SerreUniformity.cmJInvariants := rfl

theorem period_classification_from_D01 : PeriodClassification := by
  intro E _ h
  exact SerreUniformity.mem_cmJInvariants_of_hasComplexMultiplication E h

#print axioms same_period_definition
#print axioms same_rational_list
#print axioms period_classification_from_D01

end SatoTateElliptic
