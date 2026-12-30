import TwoBranches
open V13 Set MeasureTheory

namespace V13.Orbit.Extreme

/-- The count criterion with the minimum unfolded into the actual vertex,
interior, volume and strict boundary conditions. -/
theorem original (n : ℕ) : witness n ↔
    ∃ m ≤ n, ∃ v : Fin m → EuclideanSpace ℝ (Fin 3),
      Function.Injective v ∧
      let K := convexHull ℝ (Set.range v)
      K.extremePoints ℝ = Set.range v ∧
      (interior K).Nonempty ∧
      let G := (volume.real K)⁻¹ • ∫ x in K, x
      G ∈ interior K ∧
      ∃! x, x ∈ frontier K ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ y ∈ frontier K, y ≠ x → dist y x < ε → ‖y-G‖ < ‖x-G‖ := by
  rw [← V13.Orbit.Extreme.atMost]
  constructor
  · intro h
    obtain ⟨v,s,c,w⟩ := (show attainable minimum from least.1)
    exact ⟨minimum,h,v,s.inj,s.exactVertices,s.full,c,w⟩
  rintro ⟨m,le,v,i,h,f,c,w⟩
  exact (least.2 (show attainable m from ⟨v,⟨i,h,f⟩,c,w⟩)).trans le

end V13.Orbit.Extreme

#check V13.Orbit.Extreme.original
#print V13.Orbit.Extreme.witness
#print V13.Orbit.Extreme.possible
#print V13.Orbit.Extreme.spatial
#print V13.Orbit.Extreme.planar
#print V13.Orbit.Extreme.pinned
#print V13.Orbit.Extreme.fixedPlane
#print V13.Orbit.heightLP
#print axioms V13.Orbit.Extreme.original
