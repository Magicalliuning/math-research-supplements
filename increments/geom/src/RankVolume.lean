import SimplexLaw
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/- The elementary determinant formula used both by the cone partition and by
normalization of the squared complex coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def shear (u : X) (L : X →ₗ[ℝ] ℝ) : X →ₗ[ℝ] X :=
  LinearMap.id - (LinearMap.toSpanSingleton ℝ X u).comp L

omit [FiniteDimensional ℝ X] in
lemma shear_apply (u : X) (L : X →ₗ[ℝ] ℝ) (x : X) : shear u L x = x - L x • u := rfl

lemma shear_det (u : X) (L : X →ₗ[ℝ] ℝ) : LinearMap.det (shear u L) = 1 - L u := by
  let b := Module.finBasis ℝ X
  let c := Module.Basis.singleton Unit ℝ
  rw [← LinearMap.det_toMatrix b, shear, map_sub, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, Matrix.det_one_sub_mul_comm,
    ← LinearMap.toMatrix_comp c b c, Matrix.det_unique, Matrix.sub_apply,
    Matrix.one_apply_eq, LinearMap.toMatrix_apply]
  simp [c]

lemma shift_image [MeasurableSpace X] [BorelSpace X]
    (ρ : Measure X) [ρ.IsAddHaarMeasure] (u : X) (L : X →ₗ[ℝ] ℝ) (b : ℝ) (S : Set X) :
    ρ ((fun x => x - (L x + b) • u) '' S) = ENNReal.ofReal |1 - L u| * ρ S := by
  have e : (fun x => x - (L x + b) • u) = (fun y => -(b • u) + y) ∘ shear u L := by
    funext x
    rw [Function.comp_apply, shear_apply, add_smul]
    abel
  rw [e, image_comp, ← measure_preimage_add ρ (-(b • u)), preimage_image_eq _
    (add_right_injective _), Measure.addHaar_image_linearMap, shear_det]

end SimplexCone
