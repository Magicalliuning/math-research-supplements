import Signed
open V13 V13.Orbit

theorem V13.Orbit.signedCount (n : ℕ) :
    attainable n ↔ ∃ (v : Fin n → E) (r : Fin n) (p : Fin n → Fin n),
      Shape v ∧ (∀ i, i ≠ r → p i ≠ i ∧ 0 ≤ slack v p i) ∧ signedTest v r p := by
  constructor
  · rintro hn
    obtain ⟨v,r,p,c⟩ := (exactCount _).mp hn
    obtain ⟨u,s,w,t⟩ := (signFixed r p).mp ⟨v,c.1,restore c⟩
    exact ⟨u,r,p,s,fun i n => ⟨(w i n).1,(arrow_iff s _ _).mp (w i n).2⟩,t⟩
  · rintro ⟨v,r,p,h,steps,_⟩
    have w : works v r p :=
      fun i n => ⟨(steps i n).1,(arrow_iff h _ _).mpr (steps i n).2⟩
    obtain ⟨_,red,_⟩ := transfer h w
    exact (exactCount _).mpr ⟨_,r,p,red⟩

#check V13.Orbit.signedCount
#print V13.Orbit.signedTest
#print V13.Orbit.contrast
#print V13.Orbit.loss
#print axioms V13.Orbit.permitted
#print axioms V13.Orbit.catches
#print axioms V13.Orbit.signLaw
#print axioms V13.Orbit.signFixed
#print axioms V13.Orbit.signedCount
