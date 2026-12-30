import Minimum

#print Attain.counts
#print Ambient.mono
#print Ambient.unstable
#print Ambient.centre3
#print Unordered.number
#print Unordered.foot
#check Block.bounds
#check Attain.maximizer
#check Attain.fifteen
#check Attain.sixteen
#check Attain.minimum
#check Attain.closedMinimum

example : IsLeast (Attain.counts false) 15 := Attain.minimum
example : IsLeast (Attain.counts true) 16 := Attain.closedMinimum

#print axioms Block.bounds
#print axioms Pyramid.base16
#print axioms Pyramid.mass16
#print axioms Pyramid.signs16
#print axioms Pyramid.baseB
#print axioms Pyramid.massB
#print axioms Pyramid.signsB
#print axioms Pyramid.mirror16
#print axioms Attain.facets
#print axioms Attain.validNext
#print axioms Attain.advance
#print axioms Attain.atVert
#print axioms Attain.atNext
#print axioms Attain.turn
#print axioms Attain.side
#print axioms Attain.face
#print axioms Attain.poly
#print axioms Attain.wedge
#print axioms Attain.rowSum
#print axioms Attain.massEq
#print axioms Attain.inputAreaEq
#print axioms Attain.inputMomentEq
#print axioms Attain.positive
#print axioms Attain.actualVolume
#print axioms Attain.ratio
#print axioms Attain.centreEq
#print axioms Attain.centreInterior
#print axioms Attain.finite
#print axioms Attain.finitePool
#print axioms Attain.flatMem
#print axioms Attain.nodeFlat
#print axioms Attain.nodeTip
#print axioms Attain.nodeMem
#print axioms Attain.index
#print axioms Attain.bodyEq
#print axioms Attain.noncol
#print axioms Attain.horizontal
#print axioms Attain.off
#print axioms Attain.product
#print axioms Attain.signRules
#print axioms Attain.interiorPoint
#print axioms Attain.maximizer
#print axioms Attain.one
#print axioms Attain.checkedB
#print axioms Attain.checked16
#print axioms Attain.projection
#print axioms Attain.within
#print axioms Attain.closedFoot
#print axioms Attain.poolBound
#print axioms Attain.sharp
#print axioms Attain.fifteen
#print axioms Attain.sixteen
#print axioms Attain.minimum
#print axioms Attain.closedMinimum
