import BeamSpatial
import FanCheck

/-! The prescribed projection itself exposes all thirteen labels.
The result is stated with the uniform volume integral and the strict
local maximum on the frontier, without a face or tree assumption. -/
open V13.Screen V13.Screen.Profile V13.Orbit Set MeasureTheory
namespace V13.Barrier.Beam

def normalI (i : Idx) : IP :=
  ((pts (i+1)).2-(pts (i-1)).2, (pts (i-1)).1-(pts (i+1)).1)

theorem observe : ∀ (i j : Idx), j ≠ i →
    evalI (normalI i) (pts j) < evalI (normalI i) (pts i) := by decide +kernel

noncomputable section
variable {v : Idx → E} {a b c : E}

theorem allExtreme (h : View pts v a b) : Shape v := by
  let U := fun i => ((normalI i).1:ℝ) • a + ((normalI i).2:ℝ) • b
  have f (i j) : inner ℝ (U i) (v j) = evalI (normalI i) (pts j) := by
    simp [U,inner_add_left,real_inner_smul_left,h.first,h.second,evalI]
  have lt (i j) (n : j ≠ i) : inner ℝ (U i) (v j) < inner ℝ (U i) (v i) := by
    rw [f,f];exact_mod_cast observe i j n
  refine ⟨?_,Subset.antisymm extremePoints_convexHull_subset ?_,h.body.full⟩
  · intro i j e
    exact by_contra fun ne => (lt j i ne).ne (congrArg _ e)
  rintro _ ⟨i,rfl⟩
  apply Tet.expose (w:=U i) (mem_range_self _)
  rintro _ ⟨j,rfl⟩ ne
  exact lt i j (fun e => ne (congrArg v e))

def uniqueAtBoundary (K : Set E) :=
  let G := (volume.real K)⁻¹ • ∫ x in K, x
  ∃! x : E, x ∈ frontier K ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ y ∈ frontier K, y ≠ x → dist y x < ε → ‖y-G‖ < ‖x-G‖

theorem exclusion (h : View pts v a b) (fr : frame a b c) :
    ¬uniqueAtBoundary (hull v) := by
  rintro ⟨R,yes,only⟩
  apply noMono (allExtreme h) h.first h.second fr R
  intro x
  refine ⟨fun hx => only x hx,?_⟩
  rintro rfl
  exact yes

theorem canonical : frame (axis 0) (axis 1) (axis 2) := by
  intro U V
  simp [axis,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  ring

def lifted (z : Idx → ℝ) (i : Idx) := Tet.pt (pts i).1 (pts i).2 (z i)

theorem anyHeight (z : Idx → ℝ) (full : (interior (hull (lifted z))).Nonempty) :
    (hull (lifted z)).extremePoints ℝ = range (lifted z) ∧
    Function.Injective (lifted z) ∧ ¬uniqueAtBoundary (hull (lifted z)) := by
  have h : View pts (lifted z) (axis 0) (axis 1) := by
    refine ⟨fullBody full,?_,?_⟩ <;> intro i <;>
      simp [lifted,axis,Tet.pt,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  exact ⟨(allExtreme h).exactVertices,(allExtreme h).inj,exclusion h canonical⟩

end
end V13.Barrier.Beam
#print V13.Barrier.Beam.uniqueAtBoundary
#check V13.Barrier.Beam.anyHeight
#print axioms V13.Barrier.Beam.allExtreme
#print axioms V13.Barrier.Beam.exclusion
#print axioms V13.Barrier.Beam.anyHeight
