import Contacts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Join

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Stack := ℝ × Plane

def xy (p : P) : Plane := (p.x,p.y)
def stack (t : V) : Stack := (t.z,xy t.p)
def planar (w : ℕ → P) (n : ℕ) : Set Plane :=
  {q | Body w n ⟨q.1,q.2⟩}
def points (w : ℕ → P) (n : ℕ) : Set Plane :=
  Set.range (fun i : Fin (n+1) => xy (w i))

variable (w : ℕ → P) (n : ℕ) (t : V)

theorem planarHull : planar w n = convexHull ℝ (points w n) := by
  apply Set.Subset.antisymm
  · have step (p : P) (hp : Body w n p) : xy p ∈ convexHull ℝ (points w n) := by
      induction hp with
      | vertex i hi => exact subset_convexHull ℝ _ ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
      | blend _ _ s a b x y =>
        exact convex_convexHull ℝ _ x y (sub_nonneg.mpr b) a (sub_add_cancel 1 s)
    exact fun q h => step ⟨q.1,q.2⟩ h
  apply convexHull_min
  · rintro _ ⟨i,rfl⟩
    exact Body.vertex i (Nat.le_of_lt_succ i.isLt)
  intro p hp q hq a b ha hb e
  rw [show a=1-b by linarith]
  exact Body.blend hp hq b hb (by linarith)

theorem planarCompact : IsCompact (planar w n) := by
  rw [planarHull]
  exact (Set.finite_range _).isCompact_convexHull ℝ

def ground : Plane →ₗ[ℝ] Stack where
  toFun q := (0,q)
  map_add' p q := by simp
  map_smul' c p := by simp

def generators : Set Stack := insert (stack t) (ground '' points w n)
def cone : Set Stack := convexHull ℝ (generators w n t)

theorem finiteGenerators : (generators w n t).Finite :=
  ((Set.finite_range _).image ground).insert _

theorem coneCompact : IsCompact (cone w n t) :=
  (finiteGenerators w n t).isCompact_convexHull ℝ

/-- Exact membership, including the base and apex. -/
theorem coneSolid (q : Stack) :
    q ∈ cone w n t ↔ Solid w n t ⟨⟨q.2.1,q.2.2⟩,q.1⟩ := by
  have ne : (ground '' points w n).Nonempty := (Set.range_nonempty _).image ground
  rw [cone,generators,convexHull_insert ne,← ground.image_convexHull,← planarHull,
    mem_convexJoin]
  constructor
  · rintro ⟨_,rfl : _ = stack t,_,⟨p,h,rfl⟩,m⟩
    rw [segment_symm,segment_eq_image] at m
    obtain ⟨s,hs,rfl⟩ := m
    refine ⟨s,hs,⟨p.1,p.2⟩,h,rfl,?_⟩
    change (1-s)*0+s*t.z=t.z*s
    ring
  rintro ⟨s,hs,p,h,e,g⟩
  refine ⟨stack t,rfl,ground (xy p),⟨xy p,h,rfl⟩,?_⟩
  rw [segment_symm,segment_eq_image]
  refine ⟨s,hs,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change (1-s)*0+s*t.z=q.1
    change q.1=t.z*s at g
    rw [g];ring
  · exact (congrArg P.x e).symm
  · exact (congrArg P.y e).symm

def fiber (z : ℝ) : Set Plane := {q | (z,q) ∈ cone w n t}

theorem sectionAt (high : 0<t.z) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    fiber w n t (t.z*s)=planar (Chord.layer w t.p s) n := by
  ext q
  exact (coneSolid w n t (t.z*s,q)).trans (actual w n t high _ hs)

theorem sectionOutside (high : 0<t.z) {z : ℝ} (hz : z ∉ Set.Icc 0 t.z) :
    fiber w n t z=∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro q h
  obtain ⟨s,hs,_,_,_,g⟩ := (coneSolid w n t (z,q)).mp h
  change z=t.z*s at g
  exact hz (g.symm ▸ show t.z*s ∈ Set.Icc 0 t.z from
    ⟨mul_nonneg high.le hs.1,mul_le_of_le_one_right high.le hs.2⟩)

end
end Ambient
