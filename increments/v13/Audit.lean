import Main
open V13
#print V13.Shape
#print V13.unstable
#print V13.centroid
#print V13.attainable
#print V13.pack
#print V13.survives
#print V13.passes
#check V13.reduction
#check V13.fixedMap
#print axioms V13.boundaryIff
#print axioms V13.Body.inside
#print axioms V13.budget_iff
#print axioms V13.commonPack
#print axioms V13.exactGraph
#print axioms V13.fixedMap
#print axioms V13.criterion
#print axioms V13.reduction
example : attainable 13 ↔ ∃ v : Fin 13 → EuclideanSpace ℝ (Fin 3), Shape v ∧
    ∀ s, pack (hull v) s → (∀ a ∈ s, a.2 ≤ 1/2) → passes v s := reduction 13
