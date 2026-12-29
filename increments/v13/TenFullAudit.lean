import Ten
open V13 Set MeasureTheory
#check V13.intervalTen
#print V13.attainable
#print V13.Shape
#print V13.unstable
#print V13.mass
#print V13.centroid
#print V13.minimum
#print axioms V13.least
#print axioms V13.intervalTen

/-- Type check with the problem unfolded down to the volume integral,
actual extreme points and metric frontier predicate. -/
example : ∃ m : ℕ, 10 ≤ m ∧ m ≤ 14 ∧ IsLeast
    {n : ℕ | ∃ v : Fin n → EuclideanSpace ℝ (Fin 3),
      Function.Injective v ∧
      let K := convexHull ℝ (Set.range v)
      K.extremePoints ℝ = Set.range v ∧
      (interior K).Nonempty ∧
      let G := (volume.real K)⁻¹ • ∫ x in K, x
      G ∈ interior K ∧
      ∃! x, x ∈ frontier K ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ y ∈ frontier K, y ≠ x → dist y x < ε → ‖y-G‖ < ‖x-G‖} m := by
  refine ⟨minimum,intervalTen.1,intervalTen.2,?_,?_⟩
  · obtain ⟨v,h,c,m⟩ := (show attainable minimum from least.1)
    exact ⟨v,h.inj,h.exactVertices,h.full,c,m⟩
  · rintro n ⟨v,i,h,f,c,m⟩
    exact least.2 (show attainable n from ⟨v,⟨i,h,f⟩,c,m⟩)
