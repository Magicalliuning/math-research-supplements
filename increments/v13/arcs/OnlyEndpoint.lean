import ArcGeometry
import D3Complete

/-! The only possible root on eight true corners is at the end of the
recovered path. All comparisons use the original spatial centroid. -/
open V13.Shell V13.ShortFan V13.Separation V13.FanCover V13.Orbit Set
noncomputable section
namespace V13.Arc

variable {ι : Type} {X v : ι → E} {r : ι} {p : ι → ι}
  {K : Set E} {L : E →ₗ[ℝ] E}

def singleArm (r : ι) (p : ι → ι) :=
  ∃ t : ι → ℕ, depthLaw r p t ∧ ∃ u, t u=7 ∧ ∀ i, ∃ j ≤ 7, p^[j] u=i

theorem endpoint (h : Body K) (same : hull X = view K L '' K)
    (nz : X r ≠ 0) (lo : V13.Separation.support X 0) (ok : V13.Separation.allowed X r p)
    (arms : longSide r p) : singleArm r p := by
  obtain ⟨d,hd,u,b,he,all,_⟩ := arms
  rcases he with ⟨a,z⟩|⟨a,g⟩
  · refine ⟨d,hd,u,a,fun i => ?_⟩
    rcases all i with ⟨j,le,eq⟩|⟨j,le,eq⟩
    · exact ⟨j,by omega,eq⟩
    have e := hd.iter le
    rw [eq] at e
    exact ⟨d u,by omega,(hd.reaches u).trans ((hd.zero i).mp (by omega)).symm⟩
  have tree : rooted r p := ⟨d,fun i ne => by have := hd.2 i ne;omega⟩
  have sp := fromArms (d:=3) (k:=3) (s:=1) hd ok a g.le all
  exact False.elim (rejectSpan sp h same nz lo (radius tree ok) (by decide)
    (by decide) (by decide) D3.full)

theorem observedEndpoint [Fintype ι] (bx : box v r) (tree : rooted r p)
    (nz : L ≠ 0) (ok : V13.Separation.allowed (observation v L) r p)
    (small : (Corners (observation v L)).ncard ≤ 8) :
    ∃ (a : Corners (observation v L)) (q : Corners (observation v L) → Corners (observation v L)),
      a.val = observation v L r ∧ (Corners (observation v L)).ncard = 8 ∧
      V13.Separation.allowed (fun j => j.val) a q ∧ singleArm a q := by
  obtain ⟨a,q,eq,sz,good,arms⟩ := ofCorners bx tree nz ok small
  have nr : a.val ≠ 0 := by rw [eq];exact rootNotFlat bx (radius tree ok) nz
  exact ⟨a,q,eq,sz,good,endpoint (fullBox bx) ((cornerHull _).trans (viewed v L)) nr
    (cornersSupport (observed (zeroSupport (fullBox bx)) L)) good arms⟩

end V13.Arc
#print V13.Arc.singleArm
#print axioms V13.Arc.endpoint
#print axioms V13.Arc.observedEndpoint
