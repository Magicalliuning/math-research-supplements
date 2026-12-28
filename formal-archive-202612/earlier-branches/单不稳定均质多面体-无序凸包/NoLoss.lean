import UnorderedBounds

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

variable {A : Set E} {q : E}

theorem vertexSet (fin : A.Finite) (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A) :
    (convexHull ℝ (insert q A)).extremePoints ℝ =
      insert q ((convexHull ℝ A).extremePoints ℝ) := by
  obtain ⟨u⟩ := adapt nc off
  have h : u.T '' convexHull ℝ (insert q A) = body u.S u.t := by
    rw [rigidHull,Set.image_insert_eq,u.base,u.tip];rfl
  apply Set.image_injective.mpr u.T.injective
  rw [← movedSites,h,exactSites (u.finite fin) u.high,rangeLabels,Set.image_insert_eq,
    ← movedSites,u.hull,floorSites,u.tip]
  rfl

theorem outlineSubset (nc : ¬Collinear ℝ A) (q : E) :
    (outline A nc q).extremePoints ℝ ⊆
      insert (foot A nc q) ((convexHull ℝ A).extremePoints ℝ) := by
  rw [projectedHull]
  intro x hx
  by_cases g : x=foot A nc q
  · exact Or.inl g
  have a := (Set.mem_insert_iff.mp (extremePoints_convexHull_subset hx)).resolve_left g
  have m := convexHull_mono (𝕜:=ℝ) (Set.subset_insert (foot A nc q) A)
  exact Or.inr (mem_extremePoints_iff_forall_segment.mpr
    ⟨subset_convexHull ℝ _ a,fun y hy z hz =>
      (mem_extremePoints_iff_forall_segment.mp hx).2 y (m hy) z (m hz)⟩)

/-- At the putative minimum every true base vertex survives as a true
projected vertex. The apex contributes one more, outside the base. -/
theorem equalityCase {U : Lens.Potentials} (pass : Lens.test U=true)
    (fin : A.Finite) (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A)
    (one : mono (convexHull ℝ (insert q A)))
    (eq : number (convexHull ℝ (insert q A))=15) :
    foot A nc q ∉ convexHull ℝ A ∧ number (convexHull ℝ A)=14 ∧
    (outline A nc q).extremePoints ℝ =
      insert (foot A nc q) ((convexHull ℝ A).extremePoints ℝ) := by
  obtain ⟨a,_,b⟩ := bounds pass fin nc off one
  have out : foot A nc q ∉ convexHull ℝ A := fun h => by have := b h;omega
  rw [basePlusOne fin nc off] at eq
  have sz : number (convexHull ℝ A)=14 := by omega
  refine ⟨out,sz,Set.eq_of_subset_of_ncard_le (outlineSubset nc q) ?_
    ((fin.subset extremePoints_convexHull_subset).insert _)⟩
  exact (Set.ncard_insert_le _ _).trans (show number (convexHull ℝ A)+1 ≤
    number (outline A nc q) by omega)

end
end Unordered
