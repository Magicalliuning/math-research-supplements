import CompactWalk
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

open Set MeasureTheory
noncomputable section
namespace V13.Shell

variable {K : Set E} {R : E}
def cover4 (K : Set E) (R : E) :=
  K ⊆ closure (convexHull ℝ (ends K (centroid K) R 4))

theorem insideBounds (co : cover4 K R) :
    ∀ z ∈ K, ‖z-centroid K‖ ≤ ‖R-centroid K‖ := by
  intro z hz
  rw [← dist_eq_norm,← Metric.mem_closedBall]
  refine closure_minimal (convexHull_min ?_ (convex_closedBall _ _)) Metric.isClosed_closedBall (co hz)
  intro y w
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact walkRadius w

theorem withinFaces (h : Body K) (co : cover4 K R) (n : R-centroid K ≠ 0) {V : E}
    (ort : inner ℝ (R-centroid K) V = 0) (eq : ‖V‖^2 = ‖R-centroid K‖^2) :
    (chart h _ V n eq (insideBounds co)).supports faces := by
  let F := chart h _ V n eq (insideBounds co)
  intro z hz l hl
  let C := {w | 0 ≤ value l (F.x w) (F.y w)}
  have cv : Convex ℝ C := by
    intro x hx y hy a b ha hb ab
    change 0 ≤ value l (F.x _) (F.y _)
    rw [show a • x + b • y = H (x,b) y by
      change _ = (1-b) • x + b • y;rw [show 1-b = a by linarith],F.affineX,F.affineY]
    have lin : value l ((1-b)*F.x x+b*F.x y) ((1-b)*F.y x+b*F.y y) =
        (1-b)*value l (F.x x) (F.y x)+b*value l (F.x y) (F.y y) := by unfold value;ring
    rw [lin]
    exact add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg hb hy)
  have cl : IsClosed C := by
    have cx := F.cx
    have cy := F.cy
    exact isClosed_le continuous_const (by unfold value;fun_prop)
  have gen : ends K (centroid K) R 4 ⊆ C :=
    fun _ path => fromTip path n ort eq (validAll l hl)
  exact closure_minimal (convexHull_min gen cv) cl (co hz)

theorem proper (h : Body K) (memR : R ∈ K) (ne : R ≠ centroid K) : ¬cover4 K R := by
  intro co
  obtain ⟨Y,path,dir⟩ := coveredMin h memR co
  obtain ⟨P,mem,step,tail⟩ : ∃ P, P ∈ K ∧ canStep (R-centroid K) (P-centroid K) ∧
      Walk K (centroid K) 3 P Y := by
    cases path with
    | cons _ step t => exact ⟨_,t.start,step,t⟩
  obtain ⟨V,ort,eq,hit⟩ := bendPath ne step tail dir
  have n := sub_ne_zero.mpr ne
  let F := chart h _ V n eq (insideBounds co)
  have all : F.supports faces := withinFaces h co n ort eq
  have rx : F.x R = 1 := by
    change inner ℝ (R-centroid K) (R-centroid K) / _ = 1
    rw [real_inner_self_eq_norm_sq,div_self (sq_pos_of_pos (norm_pos_iff.mpr n)).ne']
  have ry : F.y R = 0 := by
    change inner ℝ V (R-centroid K) / _ = 0
    rw [real_inner_comm,ort,zero_div]
  have gx : F.x (centroid K) = 0 := by
    change inner ℝ _ (centroid K-centroid K) / _ = 0
    rw [sub_self,inner_zero_right,zero_div]
  have gy : F.y (centroid K) = 0 := by
    change inner ℝ _ (centroid K-centroid K) / _ = 0
    rw [sub_self,inner_zero_right,zero_div]
  have base : F.atPoint 1000 0 := ⟨R,memR,by rw [rx];norm_num,by rw [ry];norm_num⟩
  change reaches (F.x P) (F.y P) _ _ ∨ reaches (F.x P) (F.y P) _ _ at hit
  rcases hit with low|high
  · apply forbidden0 h all base
    apply force h memR mem rx ry gx gy
    simpa only [Int.cast_ofNat] using low
  apply forbidden1 h all base
  apply force h memR mem rx ry gx gy
  simpa only [Int.cast_ofNat] using high

theorem directionGap (h : Body K) (memR : R ∈ K) (ne : R ≠ centroid K) :
    ∃ (u z : E) (d : ℝ), z ∈ K ∧ 0 < d ∧ ∀ y, Walk K (centroid K) 4 R y →
      inner ℝ u (y-centroid K)+d ≤ inner ℝ u (z-centroid K) := by
  obtain ⟨z,hz,no⟩ := Set.not_subset.mp (proper h memR ne)
  obtain ⟨f,t,small,big⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _).closure isClosed_closure no
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f,z,f z-t,hz,sub_pos.mpr big,fun y hy => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply,map_sub,map_sub]
  linarith only [small y (subset_closure (subset_convexHull ℝ _ hy))]

end V13.Shell
#check V13.Shell.directionGap
#print V13.Shell.cover4
#print axioms V13.Shell.endsCompact
#print axioms V13.Shell.proper
#print axioms V13.Shell.directionGap
