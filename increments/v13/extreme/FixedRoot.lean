import JointBalance
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A rotation or reflection fixes the unit root in one prescribed direction.
The moment test always uses the new volume centroid. -/
open Submodule
noncomputable section
namespace V13.Orbit.Motion

variable {n : ℕ} {X : Labels n → E} {p : Tree n} {R : E}

def north := axis 0

theorem northUnit : ‖north‖=1 := by
  change ‖EuclideanSpace.single (0:Fin 3) (1:ℝ)‖=1
  simp

theorem moveBalance (e : E ≃ₗᵢ[ℝ] E) (root : X 0=R) (b : balance X R) :
    balance (e ∘ X) (e R) := by
  obtain ⟨body,cen⟩ := (balance_iff root).mp b
  apply (balance_iff (show (e ∘ X) 0 = e R from congrArg e root)).mpr
  have eq : anchorAt (e ∘ X) (e R) = e.toLinearEquiv ∘ anchorAt X R := by
    funext i
    exact (map_sub e _ _).symm
  rw [eq]
  constructor
  · apply fullBody
    rw [linearHull]
    change (interior (e.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph '' _)).Nonempty
    rw [← Homeomorph.image_interior]
    exact body.full.image _
  rw [linearHull,linearCentroid body,cen,map_neg]
  rfl

theorem rotateToNorth (unit : ‖R‖=1) (root : X 0=R) (b : balance X R)
    (path : ∀ i, i ≠ 0 → canStep (X (p i)) (X i)) :
    ∃ Y : Labels n → E, Y 0=north ∧ balance Y north ∧
      ∀ i, i ≠ 0 → canStep (Y (p i)) (Y i) := by
  let e := reflection (ℝ ∙ (R-north))ᗮ
  have hit : e R = north := reflection_sub (unit.trans northUnit.symm)
  refine ⟨e ∘ X,(congrArg e root).trans hit,?_,fun i ne => ?_⟩
  · exact hit ▸ moveBalance e root b
  simpa only [Function.comp_apply,canStep,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.inner_map_map] using path i ne

theorem fixed_iff (order : forward p) :
    (∃ v, rawPass v p) ↔ ∃ X : Labels n → E, X 0=north ∧ balance X north ∧
      ∀ i, i ≠ 0 → canStep (X (p i)) (X i) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨X,R,u,b,o,path⟩ := normalizeRaw order h
    exact rotateToNorth u o b path
  rintro ⟨X,root,b,path⟩
  obtain ⟨u,nu,eq⟩ := (generatesAll order).mp ⟨root,path⟩
  exact (controls order).mpr ⟨north,u,northUnit,nu,by rw [eq];exact b⟩

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.moveBalance
#print axioms V13.Orbit.Motion.rotateToNorth
#print axioms V13.Orbit.Motion.fixed_iff
