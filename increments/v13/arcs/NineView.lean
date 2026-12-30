import ArcJoint
import ArcSource
import ShortVolume

/-! At least nine genuine corners in every nonzero passing observation.
There is no assumption on the number of hidden source positions. -/
open V13.Shell V13.ShortFan V13.Separation V13.FanCover V13.Orbit V13.Diameter
open V13.Orbit.Motion Set MeasureTheory
noncomputable section
namespace V13.Arc

variable {ι : Type} [Fintype ι] {X v : ι → E} {r : ι} {p : ι → ι}
  {K : Set E} {L : E →ₗ[ℝ] E}

theorem nineView (body : Body K) (same : hull X = view K L '' K)
    (nz : X r ≠ 0) (low : V13.Separation.support X 0)
    (tree : rooted r p) (ok : V13.Separation.allowed X r p) :
    9 ≤ (Corners X).ncard := by
  classical
  by_contra! lt
  have f : (Corners X).Finite := (finite_range X).subset extremePoints_convexHull_subset
  let _ := f.fintype
  obtain ⟨a,q,eq,down,pass⟩ := recoverCorners tree ok
  have size : Fintype.card (Corners X) ≤ 8 := by rw [fintypeCard_eq_ncard];omega
  have nr : a.val ≠ 0 := by rw [eq];exact nz
  have h := cornersSupport low
  have eqn := (cornerHull X).trans same
  have arms := (pathAtEight size (V13.Diameter.seven down pass nr h)).2
  have long := twoPositions body eqn nr h pass arms
  have path := endpoint body eqn nr h pass long
  exact noEndpoint body eqn nr h pass combined.1 combined.2.1 combined.2.2 path

theorem anyImage (body : Body K) (same : hull X = view K L '' K)
    (nz : L ≠ 0) (tree : rooted r p) (ok : V13.Separation.allowed X r p) :
    9 ≤ (Corners X).ncard :=
  nineView body same (imageRoot body same nz (radius tree ok)) (supportOfImage body same) tree ok

theorem nine (bx : box v r) (tree : rooted r p)
    (nz : L ≠ 0) (ok : V13.Separation.allowed (observation v L) r p) :
    9 ≤ (Corners (observation v L)).ncard :=
  jointNine seams earlierFacts laterFacts bx tree nz ok

theorem flatNine {a b : E} (bx : box v r) (tree : rooted r p)
    (na : a ≠ 0) (ok : flatSteps v r p a b) :
    9 ≤ (Corners (observation v (project a b))).ncard :=
  nine bx tree (projectNZ na b) (projectionPass ok)

theorem atMostFour (v : Fin 13 → E) {r : Fin 13} {p : Fin 13 → Fin 13}
    (bx : box v r) (tree : rooted r p) (nz : L ≠ 0)
    (ok : V13.Separation.allowed (observation v L) r p) :
    13 - (Corners (observation v L)).ncard ≤ 4 := by
  have := nine bx tree nz ok
  omega

theorem volumeCut {c : Controls 12} (z : defect c = 0)
    (few : (Corners (output c)).ncard ≤ 8) : volumeValue c = 0 := by
  apply le_antisymm _ ENNReal.toReal_nonneg
  by_contra! pos
  obtain ⟨h,same,nz,low⟩ := generatedFrame pos z
  obtain ⟨p,t,w⟩ := outputSteps c
  have good : V13.Separation.allowed (output c) 0 p :=
    fun i n => by rw [real_inner_comm];exact w i n
  have e := nineView h same nz low (forwardRooted t) good
  omega

end V13.Arc
#check V13.Arc.nineView
#check V13.Arc.flatNine
#print axioms V13.Arc.nineView
#print axioms V13.Arc.anyImage
#print axioms V13.Arc.nine
#print axioms V13.Arc.flatNine
#print axioms V13.Arc.atMostFour
#print axioms V13.Arc.volumeCut
