import Silhouette

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

open MeasureTheory
variable {A : Set E} {q : E} {U : Lens.Potentials}

theorem coordMass {S : Set Plane} {t : V} (fs : S.Finite) (dim : full S)
    (high : 0<t.z) : 0 < volume.real (body S t) := by
  let _ := (finiteSites fs).fintype
  obtain ⟨d⟩ := circuit fs dim
  obtain ⟨a⟩ := nonemptySites fs dim
  have pos := positiveMass (d.base a t high) (d.poly a)
  change 0 < volume.real (Ambient.pyramid (d.walk a) (Fintype.card (sites S)) t) at pos
  rw [original d a high] at pos
  exact pos

/-- Full dimension and the off-plane apex suffice for positive volume.
This statement is independent of the numerical certificate. -/
theorem actualMass (fin : A.Finite) (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A) :
    0 < volume.real (convexHull ℝ (insert q A)) := by
  obtain ⟨u⟩ := adapt nc off
  rw [u.solid,rigidMass]
  exact coordMass (u.finite fin) u.dimension u.high

/-- Apex over the closed base. No adjacency, cyclic record,
separation functional, lift, triangulation or frame is supplied. -/
theorem overBase (pass : Lens.test U=true) (fin : A.Finite)
    (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A)
    (one : mono (convexHull ℝ (insert q A)))
    (inside : foot A nc q ∈ convexHull ℝ A) :
    16 ≤ number (convexHull ℝ (insert q A)) := by
  obtain ⟨u⟩ := adapt nc off
  have fs := u.finite fin
  let _ := (finiteSites fs).fintype
  rw [u.solid] at one
  rw [u.bodyCount fin,Nat.card_eq_fintype_card]
  exact closedList u.T.symm pass fs u.dimension u.high (u.inside.mp inside) one

/-- Exterior projection, including aligned contact rays. -/
theorem beyondBase (pass : Lens.test U=true) (fin : A.Finite)
    (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A)
    (one : mono (convexHull ℝ (insert q A)))
    (outside : foot A nc q ∉ convexHull ℝ A) :
    15 ≤ number (outline A nc q) ∧ 15 ≤ number (convexHull ℝ (insert q A)) := by
  obtain ⟨u⟩ := adapt nc off
  have fs := u.finite fin
  let _ := (finiteSites fs).fintype
  let _ := (finiteSites (fs.insert (xy u.t.p))).fintype
  rw [u.solid] at one
  rw [u.bodyCount fin,u.outlineCount,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact outsideList u.T.symm pass fs u.dimension u.high (mt u.inside.mpr outside) one

theorem closedOutline (nc : ¬Collinear ℝ A) (inside : foot A nc q ∈ convexHull ℝ A) :
    outline A nc q = convexHull ℝ A := by
  rw [projectedHull]
  exact Set.Subset.antisymm
    (convexHull_min (Set.insert_subset inside (subset_convexHull _ _)) (convex_convexHull _ _))
    (convexHull_mono (Set.subset_insert _ _))

/-- Conditional lower bounds for an arbitrary unordered base in three-space.
Both counts are cardinalities of Mathlib sets of extreme points. -/
theorem bounds (pass : Lens.test U=true) (fin : A.Finite)
    (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A)
    (one : mono (convexHull ℝ (insert q A))) :
    15 ≤ number (outline A nc q) ∧ 15 ≤ number (convexHull ℝ (insert q A)) ∧
    (foot A nc q ∈ convexHull ℝ A → 16 ≤ number (convexHull ℝ (insert q A))) := by
  refine ⟨?_,?_,overBase pass fin nc off one⟩
  · by_cases inside : foot A nc q ∈ convexHull ℝ A
    · have h := overBase pass fin nc off one inside
      rw [closedOutline nc inside]
      rw [basePlusOne fin nc off] at h
      omega
    exact (beyondBase pass fin nc off one inside).1
  by_cases inside : foot A nc q ∈ convexHull ℝ A
  · exact le_trans (by decide : 15≤16) (overBase pass fin nc off one inside)
  exact (beyondBase pass fin nc off one inside).2

end
end Unordered
