import Second
import Counter
import Eight
import Minimum
import Long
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

#print V13.Tet.Example14.vertices
#print V13.Tet.Example14.D
#print V13.Tet.Example14.M
#check V13.Tet.Example14.upper
#print V13.minimum
#print V13.obstruction
#check V13.least
#check V13.interval
#check V13.thirteen_iff
#check V13.fourteen_iff
#print axioms V13.Tet.refMoment
#print axioms V13.Tet.cellMoment
#print axioms V13.Tet.Fan.center
#print axioms V13.Tet.checked
#print axioms V13.Tet.witness
#print axioms V13.Tet.Example14.validFan
#print axioms V13.Tet.Example14.upper
#print axioms V13.least
#print axioms V13.interval
#print axioms V13.obstruction_iff
#print axioms V13.thirteen_iff
#print axioms V13.fourteen_iff

open MeasureTheory in
example : ∃ v : Fin 14 → EuclideanSpace ℝ (Fin 3), Function.Injective v ∧
    (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v ∧
    (interior (convexHull ℝ (Set.range v))).Nonempty ∧
    let K := convexHull ℝ (Set.range v)
    let G := (volume.real K)⁻¹ • (∫ x in K, x)
    G ∈ interior K ∧ ∃! x, x ∈ frontier K ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ frontier K, y ≠ x → dist y x < ε → ‖y-G‖ < ‖x-G‖ := by
  obtain ⟨v,h,c,m⟩ := V13.Tet.Example14.upper
  exact ⟨v,h.inj,h.exactVertices,h.full,c,m⟩
#check V13.escape
#check V13.depthFive
#print V13.within
#print axioms V13.escape
#print axioms V13.depthFive
#check V13.escape133
#check V13.depthSix
#print axioms V13.escape133
#print axioms V13.depthSix
#check V13.noSeven
#check V13.intervalEight
#print axioms V13.Gram.refute
#print axioms V13.Gram.impossible
#print axioms V13.fullPathSeven
#print axioms V13.noSeven
#print axioms V13.intervalEight
example (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 3)) (hv : Shape v)
    (hm : ∃! x, unstable (hull v) (centroid (hull v)) x) : 8 ≤ n :=
  V13.intervalEight.1.trans (V13.least.2 (show attainable n from ⟨v,hv,hv.body.inside,hm⟩))
#print V13.Relax.limits
#print V13.Relax.relaxed
#check V13.Relax.Counter.sharp
#check V13.Relax.Counter.gap
#print axioms V13.Relax.weaken
#print axioms V13.Relax.necessary
#print axioms V13.Relax.lowerRelaxed
#print axioms V13.Relax.Counter.centroidEq
#print axioms V13.Relax.Counter.sharp
#print axioms V13.Relax.Counter.gap
#print V13.Cut.pairLimits
#check V13.Cut.cutBound
#check V13.Cut.twoLowest
#check V13.Cut.pairNecessary
#check V13.Cut.cutsOffExample
#print axioms V13.Cut.shellIntegral
#print axioms V13.Cut.compareMass
#print axioms V13.Cut.twoLowest
#print axioms V13.Cut.pairNecessary
#print axioms V13.Cut.cutsOffExample
