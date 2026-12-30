import ArcTurn
import OnlyEndpoint

/-! The entire eight-corner case reduces to two continuous rectangles
with a common axial cut. The cut value is independent of the input solid. -/
open V13.Shell V13.ShortFan V13.Separation V13.FanCover V13.Orbit Set
noncomputable section
namespace V13.Arc

variable {ι : Type} {X v : ι → E} {r : ι} {p : ι → ι}
  {K : Set E} {L : E →ₗ[ℝ] E} {b : ℤ}

theorem noEndpoint (h : Body K) (same : hull X = view K L '' K)
    (nz : X r ≠ 0) (lo : V13.Separation.support X 0) (ok : V13.Separation.allowed X r p)
    (neg : b ≤ 0) (early : EmptyCell 3 0 4 (earlyBox b)) (late : EmptyCell 4 0 3 (lateBox b))
    (path : singleArm r p) : False := by
  obtain ⟨t,hd,u,ht,all⟩ := path
  have tree : rooted r p := ⟨t,fun i ne => by have := hd.2 i ne;omega⟩
  have cov (i) : (∃ j ≤ t u, p^[j] u=i) ∨ (∃ j ≤ t r, p^[j] r=i) :=
    Or.inl (by rw [ht];exact all i)
  exact switch h same nz lo (radius tree ok) (fromArms (d:=3) (k:=4) hd ok ht hd.1.le cov)
    (fromArms (d:=4) (k:=3) hd ok ht hd.1.le cov) neg early late

theorem nineFromCells [Fintype ι] (bx : box v r) (tree : rooted r p)
    (nz : L ≠ 0) (ok : V13.Separation.allowed (observation v L) r p)
    (neg : b ≤ 0) (early : EmptyCell 3 0 4 (earlyBox b)) (late : EmptyCell 4 0 3 (lateBox b)) :
    9 ≤ (Corners (observation v L)).ncard := by
  by_contra! small
  obtain ⟨a,q,eq,_,good,arms⟩ := observedEndpoint bx tree nz ok (by omega)
  have nr : a.val ≠ 0 := by rw [eq];exact rootNotFlat bx (radius tree ok) nz
  exact noEndpoint (fullBox bx) ((cornerHull _).trans (viewed v L)) nr
    (cornersSupport (observed (zeroSupport (fullBox bx)) L)) good neg early late arms

end V13.Arc
#print axioms V13.Arc.noEndpoint
#print axioms V13.Arc.nineFromCells
