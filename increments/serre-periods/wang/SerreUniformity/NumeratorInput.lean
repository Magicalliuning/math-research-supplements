import SerreUniformity.AutomaticGraphs
import BakerHeegnerStark.ModularForms.QExpansion.Integral

/-!
# Using the normalized integral q-expansion of Frankie Wang

The two definitions of j agree by reduction. No comparison of kernels,
caches or versions is being used as a mathematical hypothesis.
-/
namespace SerreUniformity

theorem numerator_input : IntegralNumerator :=
  ⟨ModularForm.jInvariantIntegralNumerator,
   ModularForm.jInvariantIntegralNumerator_constantCoeff,
   ModularForm.hasSum_jInvariantIntegralNumerator⟩

#print axioms numerator_input
end SerreUniformity
