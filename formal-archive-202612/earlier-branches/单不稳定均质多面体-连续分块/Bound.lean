import Book0R
import Book1R
import Book2L
import Book2R
import Book3L
import Book3R
import Book4L
import Book4R
import Book5L
import Book5R
import Book6L
import Book6R
import Unsorted
namespace Block
open Ambient Unordered Border
noncomputable section

theorem accepted : Books :=
  ⟨B0R.pass,
    B1R.pass,
    B2L.pass,
    B2R.pass,
    B3L.pass,
    B3R.pass,
    B4L.pass,
    B4R.pass,
    B5L.pass,
    B5R.pass,
    B6L.pass,
    B6R.pass⟩

theorem exclusion {p : ℕ → Shadow.P} {n : ℕ}
    (r : Root p n) (s : Support p n) : 15 ≤ n := by
  by_contra! h
  exact planar accepted r s (by omega)

variable {A : Set E} {q : E}

theorem bounds (fin : A.Finite)
    (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A)
    (one : mono (convexHull ℝ (insert q A))) :
    15 ≤ number (outline A nc q) ∧ 15 ≤ number (convexHull ℝ (insert q A)) ∧
    (foot A nc q ∈ convexHull ℝ A → 16 ≤ number (convexHull ℝ (insert q A))) := by
  refine ⟨?_,?_,overWheel accepted fin nc off one⟩
  · by_cases inside : foot A nc q ∈ convexHull ℝ A
    · have h := overWheel accepted fin nc off one inside
      rw [closedOutline nc inside]
      rw [basePlusOne fin nc off] at h
      omega
    exact (beyondWheel accepted fin nc off one inside).1
  by_cases inside : foot A nc q ∈ convexHull ℝ A
  · exact le_trans (by decide : 15≤16) (overWheel accepted fin nc off one inside)
  exact (beyondWheel accepted fin nc off one inside).2

theorem equalityCase
    (fin : A.Finite) (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A)
    (one : mono (convexHull ℝ (insert q A)))
    (eq : number (convexHull ℝ (insert q A))=15) :
    foot A nc q ∉ convexHull ℝ A ∧ number (convexHull ℝ A)=14 ∧
    (outline A nc q).extremePoints ℝ =
      insert (foot A nc q) ((convexHull ℝ A).extremePoints ℝ) := by
  obtain ⟨a,_,b⟩ := bounds fin nc off one
  have out : foot A nc q ∉ convexHull ℝ A := fun h => by have := b h;omega
  rw [basePlusOne fin nc off] at eq
  have sz : number (convexHull ℝ A)=14 := by omega
  refine ⟨out,sz,Set.eq_of_subset_of_ncard_le (outlineSubset nc q) ?_
    ((fin.subset extremePoints_convexHull_subset).insert _)⟩
  exact (Set.ncard_insert_le _ _).trans (show number (convexHull ℝ A)+1 ≤
    number (outline A nc q) by omega)


end
end Block
