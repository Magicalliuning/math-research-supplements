import Six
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
#print V13.sink
#print V13.split
#check V13.cuts_iff
#check V13.atMost
#check V13.excludeThrough13
#print axioms V13.exactGraphOnHull
#print axioms V13.sink_has_max
#print axioms V13.cuts_iff
#print axioms V13.strip
#print axioms V13.atMost
#print axioms V13.excludeThrough13
#print V13.wide
#print V13.pathRoot
#print V13.toward
#print V13.sectionRatio
#check V13.pathRadius
#check V13.thirteen
#print axioms V13.onePoint
#print axioms V13.opposite
#print axioms V13.central
#print axioms V13.rootWalk
#print axioms V13.sectionBound
#print axioms V13.seven
#print axioms V13.pathSection
#print axioms V13.pathRadius
#print axioms V13.thirteen
#check V13.noShortCover
#check V13.sevenLower
#check V13.lower
#print axioms V13.noShortCover
#print axioms V13.fourEdges
#print axioms V13.sevenLower
#print axioms V13.lower
example (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 3)) (hv : Shape v)
    (hm : ∃! x, unstable (hull v) (centroid (hull v)) x) : 7 ≤ n :=
  lower ⟨v,hv,hv.body.inside,hm⟩
