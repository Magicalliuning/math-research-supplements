import Bound
import Extremum
import Projection
namespace Attain
open Shadow Chord Ambient
noncomputable section

open Unordered
open Pyramid (prior reflected)

theorem poolBound (p : Model) : (pool p).ncard ≤ size p + 1 := by
  apply (Set.ncard_insert_le _ _).trans
  apply Nat.add_le_add_right
  unfold base
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp)

theorem sharp {p : Model} {m : ℕ} (count : size p + 1 = m) (lo : m ≤ number (body p)) :
    number (body p) = m ∧ (body p).extremePoints ℝ = pool p := by
  have sub : (body p).extremePoints ℝ ⊆ pool p := extremePoints_convexHull_subset
  have top := (poolBound p).trans count.le
  exact ⟨le_antisymm ((Set.ncard_le_ncard sub (finitePool p)).trans top) lo,
    Set.eq_of_subset_of_ncard_le sub (top.trans lo) (finitePool p)⟩

/-- Taylor Bereiter's lattice example, reflected in the y coordinate. -/
theorem fifteen : mono (body prior) ∧ number (body prior) = 15 ∧
    (body prior).extremePoints ℝ = pool prior ∧
    foot (base prior) (noncol checkedB) (apex prior) ∉ convexHull ℝ (base prior) := by
  have m := one checkedB
  have lo := (Block.bounds (finite prior) (noncol checkedB) (off checkedB) m).2.1
  obtain ⟨sz,ext⟩ := sharp (p:=prior) (by decide : size prior + 1 = 15) lo
  exact ⟨m,sz,ext,(Block.equalityCase (finite prior) (noncol checkedB) (off checkedB) m sz).1⟩

/-- The 16-vertex example of note #2436816, with its apex foot certified in the base. -/
theorem sixteen : mono (body reflected) ∧ number (body reflected) = 16 ∧
    (body reflected).extremePoints ℝ = pool reflected ∧
    foot (base reflected) (noncol checked16) (apex reflected) ∈ convexHull ℝ (base reflected) := by
  have m := one checked16
  have lo := (Block.bounds (finite reflected) (noncol checked16) (off checked16) m).2.2 closedFoot
  obtain ⟨sz,ext⟩ := sharp (p:=reflected) (by decide : size reflected + 1 = 16) lo
  exact ⟨m,sz,ext,closedFoot⟩

/-- Actual vertex counts. The extra foot constraint is active exactly for true. -/
def counts (requireFoot : Bool) : Set ℕ :=
  {m | ∃ (A : Set E) (q : E) (_ : A.Finite) (nc : ¬ Collinear ℝ A),
    q ∉ affineSpan ℝ A ∧ mono (convexHull ℝ (insert q A)) ∧
    (requireFoot = true → foot A nc q ∈ convexHull ℝ A) ∧
    number (convexHull ℝ (insert q A)) = m}

theorem minimum : IsLeast (counts false) 15 := by
  refine ⟨⟨base prior,apex prior,finite prior,noncol checkedB,off checkedB,
    fifteen.1,by simp,fifteen.2.1⟩,?_⟩
  rintro _ ⟨A,q,fin,nc,out,m,_,rfl⟩
  exact (Block.bounds fin nc out m).2.1

theorem closedMinimum : IsLeast (counts true) 16 := by
  refine ⟨⟨base reflected,apex reflected,finite reflected,noncol checked16,off checked16,
    sixteen.1,fun _ => closedFoot,sixteen.2.1⟩,?_⟩
  rintro _ ⟨A,q,fin,nc,out,m,footIn,rfl⟩
  exact (Block.bounds fin nc out m).2.2 (footIn rfl)

end
end Attain
