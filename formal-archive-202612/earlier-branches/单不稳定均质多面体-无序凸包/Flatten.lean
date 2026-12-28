import SpatialSites
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Geometry.Euclidean.Projection

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

open EuclideanGeometry

theorem line {a b c : Plane} (ne : a≠b) (eq : det a b c=0) :
    ∃ r : ℝ, c=r • (b-a)+a := by
  simp only [det,turn,pp] at eq
  by_cases h : b.1-a.1=0
  · have k : b.2-a.2≠0 := fun j => ne (Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp j).symm)
    refine ⟨(c.2-a.2)/(b.2-a.2),?_⟩
    rw [h,zero_mul,zero_sub,neg_eq_zero] at eq
    have e := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left k)
    ext <;> simp [h,e,div_mul_cancel₀ _ k]
  refine ⟨(c.1-a.1)/(b.1-a.1),?_⟩
  ext
  · simp [div_mul_cancel₀ _ h]
  simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
  field_simp
  linarith only [eq]

theorem fromDim {S : Set Plane} (nc : ¬ Collinear ℝ S) : full S := by
  have pair : S.Nontrivial := by
    by_contra h
    apply nc
    rcases Set.eq_empty_or_nonempty S with rfl|⟨a,ha⟩
    · exact collinear_empty ℝ _
    rw [collinear_iff_of_mem ha]
    exact ⟨0,fun p hp => ⟨0,by simpa using Set.not_nontrivial_iff.mp h hp ha⟩⟩
  obtain ⟨a,A,b,B,ne⟩ := pair
  by_contra! bad
  unfold full at bad
  push Not at bad
  apply nc
  rw [collinear_iff_of_mem A]
  have s := subset_convexHull ℝ S
  exact ⟨b-a,fun c C => line ne (bad a (s A) b (s B) c (s C))⟩

variable {A : Set E} {q : E}

theorem occupied (nc : ¬ Collinear ℝ A) : Nonempty (affineSpan ℝ A) := by
  rcases Set.eq_empty_or_nonempty A with rfl|⟨x,h⟩
  · exact False.elim (nc (collinear_empty ℝ _))
  exact ⟨⟨x,subset_affineSpan ℝ A h⟩⟩

/-- Actual orthogonal projection of the apex onto the base span. -/
def foot (A : Set E) (nc : ¬ Collinear ℝ A) (q : E) : E :=
  let _ := occupied nc
  orthogonalProjection (affineSpan ℝ A) q

theorem normal (nc : ¬ Collinear ℝ A) (off : q ∉ affineSpan ℝ A) :
    q-foot A nc q ≠ 0 ∧ ∀ x ∈ A, inner ℝ (x-foot A nc q) (q-foot A nc q)=0 := by
  let _ := occupied nc
  have h : foot A nc q ∈ affineSpan ℝ A := orthogonalProjection_mem q
  refine ⟨fun e => off ((sub_eq_zero.mp e).symm ▸ h),?_⟩
  intro x hx
  have r := vsub_orthogonalProjection_mem_direction_orthogonal (affineSpan ℝ A) q
  exact (Submodule.mem_orthogonal _ _).mp r _ (AffineSubspace.vsub_mem_direction
    (show x ∈ affineSpan ℝ A from subset_affineSpan _ _ hx) h)

def vertical (r : ℝ) : E := EuclideanSpace.single 2 r

theorem stand {v : E} (ne : v≠0) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R v=vertical ‖v‖ ∧
      ∀ x, inner ℝ x v=0 → R x 2=0 := by
  let R := (ℝ ∙ (v-vertical ‖v‖))ᗮ.reflection
  have e : R v=vertical ‖v‖ := Submodule.reflection_sub (by simp [vertical])
  refine ⟨R,e,?_⟩
  intro x h
  have j := R.inner_map_map x v
  rw [h,e,vertical,EuclideanSpace.inner_single_right] at j
  simpa [ne] using j

end
end Unordered
