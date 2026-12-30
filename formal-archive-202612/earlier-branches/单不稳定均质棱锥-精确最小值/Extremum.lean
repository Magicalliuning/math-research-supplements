import Generators
import InteriorMass
import Centroid
namespace Attain
open Shadow Chord Ambient
noncomputable section

open Pyramid (Point)
variable {p : Model} {g : Point} {d : ℤ} {r : ℕ}

theorem product (h : Data p g d r) (i j : ℕ) :
    d * inner ℝ (node p i - centre3 (body p)) (node p j - node p i) =
    (Pyramid.prod (point p i) (point p j) g d:ℝ) := by
  have hd : (0:ℝ) < d := by exact_mod_cast (positive h).1
  rw [bodyEq h,node,node,scoreInner,centreEq h]
  simp only [score,toV,centre,Pyramid.prod]
  push_cast
  field_simp
  ring

theorem signRules (h : Data p g d r) : r < size p + 1 ∧
    (∀ j < size p + 1, r ≠ j → Pyramid.prod (point p r) (point p j) g d < 0) ∧
    ∀ i < size p + 1, i ≠ r → ∃ j < size p + 1, 0 < Pyramid.prod (point p i) (point p j) g d := by
  have a := h.signs
  simp only [Pyramid.strict,Pyramid.ids,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq] at a
  refine ⟨a.1,?_,?_⟩
  · have b := a.2 r a.1
    simp only [if_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
      beq_iff_eq,decide_eq_true_eq] at b
    exact fun j hj ne => (b j hj).resolve_left ne
  intro i hi ne
  have b := a.2 i hi
  simp only [if_neg ne,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq] at b
  obtain ⟨j,hj,_,s⟩ := b
  exact ⟨j,hj,s⟩

theorem interiorPoint (h : Data p g d r) : centre3 (body p) ∈ interior (body p) := by
  apply centreInterior ((finitePool p).isCompact_convexHull ℝ) (convex_convexHull _ _)
  change 0 < MeasureTheory.volume.real (body p)
  rw [bodyEq h];exact actualVolume h

/-- The unique strict boundary maximum of the actual body, including all
points of every face and edge. -/
theorem maximizer (h : Data p g d r) (x : E) :
    unstable (body p) (centre3 (body p)) x ↔ x = node p r := by
  rw [show unstable (body p) (centre3 (body p)) x ↔ touch (pool p) (centre3 (body p)) x
      from boundaryIff (finitePool p) (interiorPoint h)]
  obtain ⟨hr,good,bad⟩ := signRules h
  have hd : (0:ℝ) < d := by exact_mod_cast (positive h).1
  constructor
  · rintro ⟨hx,small⟩
    obtain ⟨i,hi,rfl⟩ := index hx
    by_cases e : i = r
    · rw [e]
    obtain ⟨j,hj,pos⟩ := bad i hi e
    have s : (0:ℝ) < Pyramid.prod (point p i) (point p j) g d := by exact_mod_cast pos
    rw [← product h] at s
    have ne : node p j ≠ node p i := by
      intro eq;rw [eq,sub_self,inner_zero_right,mul_zero] at s
      exact lt_irrefl _ s
    exact False.elim ((mul_neg_of_pos_of_neg hd (small _ (nodeMem _ hj) ne)).not_ge s.le)
  rintro rfl
  refine ⟨nodeMem _ hr,?_⟩
  intro y hy ne
  obtain ⟨j,hj,rfl⟩ := index hy
  have a := good j hj (fun eq => ne (congrArg (node p) eq.symm))
  have b : (Pyramid.prod (point p r) (point p j) g d:ℝ) < 0 := by exact_mod_cast a
  rw [← product h] at b
  exact neg_of_mul_neg_right b hd.le

theorem one (h : Data p g d r) : mono (body p) :=
  ⟨node p r,(maximizer h _).mpr rfl, fun _ hx => (maximizer h _).mp hx⟩

end
end Attain
