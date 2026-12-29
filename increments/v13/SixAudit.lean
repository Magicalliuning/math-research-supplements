import SixReject
open V13 V13.Orbit

theorem V13.Orbit.sixCount (n : ℕ) :
    ¬attainable n ↔ ∀ (v : Fin n → E), Shape v → ∀ r p,
      (∀ i, i ≠ r → p i ≠ i) → excludes v r p := by
  constructor
  · intro no v h r p diff
    apply (six_iff h diff).mp
    intro L w
    obtain ⟨u,yes⟩ := (fixedFive r p).mp ⟨_,linearShape h L,w⟩
    exact no ((countFive _).mpr ⟨u,r,p,yes⟩)
  · intro all a
    obtain ⟨v,r,p,h⟩ := (countFive _).mp a
    have w := useWeighted h
    have bad := all v h.1 r p (fun i n => (w i n).1)
    exact rejectImage h.1 bad (LinearEquiv.refl ℝ E) w

theorem V13.Orbit.sixPaths (k : Fin 7) :
    (¬∃ v : Fin 13 → E, Shape v ∧ works v (pathRoot k) (toward k)) ↔
    ∀ v : Fin 13 → E, Shape v → excludes v (pathRoot k) (toward k) := by
  constructor
  · intro no v h
    have diff (i) (n : i ≠ pathRoot k) : toward k i ≠ i := by
      intro eq; have d := closer k i n;rw [eq] at d;omega
    exact (six_iff h diff).mp fun L w => no ⟨_,linearShape h L,w⟩
  rintro all ⟨v,h,w⟩
  exact rejectImage h (all _ h) (LinearEquiv.refl ℝ E) w

#check V13.Orbit.six_iff
#check V13.Orbit.sixCount
#check V13.Orbit.sixPaths
#print V13.Orbit.excludes
#print axioms V13.Orbit.fullFactor
#print axioms V13.Orbit.eitherMetric
#print axioms V13.Orbit.six_iff
#print axioms V13.Orbit.sixCount
#print axioms V13.Orbit.sixPaths
