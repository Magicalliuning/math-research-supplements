import Remainder
open V13 V13.Orbit
#check V13.Orbit.nearLine13
#check V13.Orbit.remainder
#print axioms V13.Orbit.radiusSq
#print axioms V13.Orbit.lossLower
#print axioms V13.Orbit.remainder
#print axioms V13.Orbit.nearLine13

theorem V13.Orbit.normalized13 {v : Fin 13 → E} {p : Fin 13 → Fin 13} {r : Fin 13}
    (b : box v r) (tree : rooted r p) (u w z : E)
    (ok : ∀ i, i ≠ r → loss v p u i + loss v p w i + loss v p z i ≤ 0)
    (norm : ‖u‖^2+‖w‖^2+‖z‖^2=1) : 1/1945 ≤ ‖w‖^2+‖z‖^2 := by
  linarith only [nearLine13 b tree u w z ok,norm]

#print axioms V13.Orbit.normalized13
