import ShortBridge
import PathTight

/-! Consequences for the parent graph and for images with eight corners. -/
open V13.Shell V13.FanCover V13.Separation V13.Orbit V13.Diameter Set
noncomputable section
namespace V13.ShortFan

variable {ι : Type} {X : ι → E} {r m : ι} {p : ι → ι} {d : ι → ℕ}
  {K : Set E} {L : E →ₗ[ℝ] E}

def misses (p : ι → ι) (d : ι → ℕ) :=
  ∀ m, d m ≤ 2 → ∃ i, 2 < d i ∧ ∀ j ≤ 3, j ≤ d i → p^[j] i ≠ m

theorem reachesRoot (hd : depthLaw r p d) (ok : V13.Separation.allowed X r p)
    {i : ι} {k : ℕ} (le : d i ≤ k) : walk X r i k :=
  rootPath ok (rank:=d) (fun j n => by have := hd.2 _ n;omega) le

theorem necessary (h : Body K) (same : hull X = view K L '' K)
    (nz : X r ≠ 0) (lo : V13.Separation.support X 0) (hd : depthLaw r p d)
    (ok : V13.Separation.allowed X r p) : misses p d := by
  intro m le
  obtain ⟨i,nr,nm⟩ := escape h same nz lo (reachesRoot hd ok le)
  refine ⟨i,lt_of_not_ge (fun q => nr (reachesRoot hd ok q)),fun j hj a eq => ?_⟩
  have path := ancestorWalk hd ok a
  rw [eq] at path
  exact nm (Walk.pad path hj)

theorem shortArm (hd : depthLaw r p d) (gap : misses p d)
    {a b : ι} (total : d a+d b=7) (cover : ∀ i,
      (∃ j ≤ d a, p^[j] a=i) ∨ (∃ j ≤ d b, p^[j] b=i)) (big : 5 ≤ d a) :
    6 ≤ d a := by
  by_contra! small
  have e : d a=5 := by omega
  have j3 : 3 ≤ d a := by omega
  have ma := hd.iter j3
  obtain ⟨i,hi,far⟩ := gap (p^[3] a) (by omega)
  rcases cover i with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · have di := hd.iter hj
    apply far (3-j) (by omega) (by omega)
    rw [← Function.iterate_add_apply,show 3-j+j=3 by omega]
  have := hd.iter hj
  omega

def longSide (r : ι) (p : ι → ι) :=
  ∃ d : ι → ℕ, depthLaw r p d ∧ ∃ a b,
    ((d a=7 ∧ d b=0) ∨ (d a=6 ∧ d b=1)) ∧
    (∀ i, (∃ j ≤ d a, p^[j] a=i) ∨ (∃ j ≤ d b, p^[j] b=i)) ∧
    ∀ i ≤ d a, ∀ j ≤ d b, p^[i] a=p^[j] b → p^[i] a=r

theorem twoPositions (h : Body K) (same : hull X = view K L '' K)
    (nz : X r ≠ 0) (lo : V13.Separation.support X 0) (ok : V13.Separation.allowed X r p)
    (arms : twoArms r p) : longSide r p := by
  obtain ⟨d,hd,a,b,total,cover,both⟩ := arms
  have gap := necessary h same nz lo hd ok
  obtain ⟨i,far⟩ := liftedFour h same nz lo
  have gt : 4 < d i := lt_of_not_ge fun le => far (reachesRoot hd ok le)
  rcases cover i with ⟨j,hj,eq⟩|⟨j,hj,eq⟩
  · have e := hd.iter hj
    rw [eq] at e
    have high := shortArm hd gap total cover (by omega)
    exact ⟨d,hd,a,b,by omega,cover,both⟩
  have e := hd.iter hj
  rw [eq] at e
  have rev := fun i => (cover i).symm
  have high := shortArm (a:=b) (b:=a) hd gap (by omega) rev (by omega)
  refine ⟨d,hd,b,a,by omega,rev,?_⟩
  intro u hu v hv eq'
  exact eq'.trans (both _ hv _ hu eq'.symm)

theorem ofCorners [Fintype ι] {v : ι → E} (bx : box v r)
    (tree : rooted r p) (nz : L ≠ 0) (ok : V13.Separation.allowed (observation v L) r p)
    (small : (Corners (observation v L)).ncard ≤ 8) :
    ∃ (a : Corners (observation v L)) (q : Corners (observation v L) → Corners (observation v L)),
      a.val = observation v L r ∧ (Corners (observation v L)).ncard = 8 ∧
      V13.Separation.allowed (fun j => j.val) a q ∧ longSide a q := by
  obtain ⟨a,q,eq,sz,good,arms⟩ := observedPath bx tree nz ok small
  have nr : a.val ≠ 0 := by rw [eq];exact rootNotFlat bx (radius tree ok) nz
  exact ⟨a,q,eq,sz,good,twoPositions (fullBox bx) ((cornerHull _).trans (viewed v L)) nr
    (cornersSupport (observed (zeroSupport (fullBox bx)) L)) good arms⟩

end V13.ShortFan
#print V13.ShortFan.longSide
#print axioms V13.ShortFan.necessary
#print axioms V13.ShortFan.twoPositions
#print axioms V13.ShortFan.ofCorners
