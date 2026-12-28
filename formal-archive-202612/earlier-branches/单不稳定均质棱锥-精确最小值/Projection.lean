import Generators
namespace Attain
open Shadow Chord Ambient
noncomputable section

open EuclideanGeometry
open Pyramid (reflected prior)
open Pyramid (Point)
variable {p : Model} {g : Point} {d : ℤ} {r : ℕ}

theorem checkedB : Data prior Pyramid.cB 93562360 10 :=
  ⟨Pyramid.baseB,Pyramid.massB,Pyramid.signsB⟩

theorem checked16 : Data reflected Pyramid.c16 1 0 :=
  ⟨Pyramid.base16,Pyramid.mass16,Pyramid.signs16⟩

def ground (p : Model) := vec ⟨(tip p).p,0⟩

theorem projection (nc : ¬ Collinear ℝ (base p)) (h : ground p ∈ convexHull ℝ (base p)) :
    Unordered.foot (base p) nc (apex p) = ground p := by
  let _ := Unordered.occupied nc
  have mem : ground p ∈ affineSpan ℝ (base p) :=
    convexHull_subset_affineSpan (𝕜:=ℝ) (base p) h
  refine coe_orthogonalProjection_eq_iff_mem.mpr ⟨mem,?_⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  have zero : (v + ground p) 2 = 0 :=
    horizontal p (AffineSubspace.vadd_mem_of_mem_direction hv mem)
  have vz : v 2 = 0 := by
    simpa [ground,vec] using zero
  change inner ℝ v (apex p - ground p) = 0
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_succ,apex,ground,vec,vz]

/-- The projection is between the leftmost vertex and the midpoint of the opposite edge. -/
theorem within : ground reflected ∈ convexHull ℝ (base reflected) := by
  let a : ℝ := (198054848822048+100000*3920330609)/(150892*3920330609)
  have cv := convex_convexHull ℝ (base reflected)
  have v (i : ℕ) (hi : i < 15) : flat reflected i ∈ convexHull ℝ (base reflected) :=
    subset_convexHull ℝ _ (flatMem i hi)
  have mid := cv (v 7 (by decide)) (v 8 (by decide))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have w := cv (v 0 (by decide)) mid (show 0 ≤ 1-a by norm_num [a])
    (show 0 ≤ a by norm_num [a]) (by ring)
  convert w using 1
  ext i
  fin_cases i <;> norm_num [a,ground,flat,vec,tip,atBase,toV,point,Pyramid.v,
    Pyramid.n,Pyramid.reflected,Pyramid.x,Pyramid.y,Pyramid.z]

theorem closedFoot :
    Unordered.foot (base reflected) (noncol checked16) (apex reflected) ∈
    convexHull ℝ (base reflected) := by
  rw [projection _ within]
  exact within

end
end Attain
