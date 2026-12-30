import Shear
import Section

open MeasureTheory Set
noncomputable section
namespace V13.Orbit

variable {ι : Type} {v : ι → E} {S : Set E}

theorem linearHull (v : ι → E) (L : E ≃ₗ[ℝ] E) : hull (L ∘ v) = L '' hull v := by
  unfold hull
  rw [Set.range_comp]
  exact (L.toLinearMap.image_convexHull _).symm

theorem linearShape (h : Shape v) (L : E ≃ₗ[ℝ] E) : Shape (L ∘ v) := by
  refine ⟨L.injective.comp h.inj,?_,?_⟩
  · rw [linearHull,← image_extremePoints L,h.exactVertices,Set.range_comp]
  · rw [linearHull]
    change (interior (L.toContinuousLinearEquiv.toHomeomorph '' hull v)).Nonempty
    rw [← Homeomorph.image_interior]
    exact h.full.image _

theorem linearCentroid (h : Body S) (L : E ≃ₗ[ℝ] E) :
    centroid (L '' S) = L (centroid S) := by
  let C := L.toContinuousLinearEquiv
  let M := C.toContinuousLinearMap
  have mass' : mass (L '' S) = |M.det| * mass S := by
    change mass (L.toLinearMap '' S) = _
    rw [mass,Measure.real,Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  have moment : (∫ x in L '' S, x) = |M.det| • L (∫ x in S, x) := by
    change (∫ x in M '' S, x) = |M.det| • C (∫ x in S, x)
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (f' := fun _ => M)
      h.compact.measurableSet (fun _ _ => M.hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ _ _ e => L.injective e) (fun x => x)]
    rw [← C.integral_comp_comm (μ:=volume.restrict S) (fun x => x)]
    simp only [integral_smul,M]
    rfl
  have nz : |M.det| ≠ 0 := abs_ne_zero.mpr L.isUnit_det'.ne_zero
  rw [centroid,centroid,mass',moment,map_smul,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ nz,mul_one]

theorem stretch (u : E) {t : ℝ} (ht : 0 ≤ t) :
    ∃ L : E ≃ₗ[ℝ] E, ∀ x y, inner ℝ (L x) (L y) =
      inner ℝ x y + t * (inner ℝ u x * inner ℝ u y) := by
  let a := Real.sqrt (1+t*‖u‖^2)
  let b := t / (1+a)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have sq : a^2 = 1+t*‖u‖^2 := Real.sq_sqrt (by positivity)
  have dn : 0 < 1+a := by positivity
  have hb : 0 ≤ b := div_nonneg ht dn.le
  have eq : 2*b + b*b*‖u‖^2 = t := by
    unfold b
    field_simp
    linear_combination -t*sq
  have pos : 0 < (Cut.rankOne u (b • u)).det := by
    rw [Cut.detRank,real_inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  refine ⟨LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr pos.ne'),?_⟩
  intro x y
  rw [LinearMap.equivOfIsUnitDet_apply,LinearMap.equivOfIsUnitDet_apply]
  change inner ℝ (x+inner ℝ u x • b • u) (y+inner ℝ u y • b • u) = _
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm u x]
  linear_combination (inner ℝ u x * inner ℝ u y) * eq

end V13.Orbit
