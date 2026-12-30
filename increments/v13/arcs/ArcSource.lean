import ArcGeometry

/-! Support and a nonvanishing root for a genuine linear observation of
any three-dimensional convex body. No normalization of the source list. -/
open V13.Shell V13.Separation V13.Orbit Set
noncomputable section
namespace V13.Arc

variable {ι : Type} {X : ι → E} {r : ι} {K : Set E} {L : E →ₗ[ℝ] E}

theorem supportOfImage [Fintype ι] (h : Body K) (same : hull X = view K L '' K) :
    V13.Separation.support X 0 := by
  intro u i
  obtain ⟨j,_,low⟩ := Finset.exists_min_image Finset.univ (fun j => inner ℝ u (X j))
    ⟨i,Finset.mem_univ _⟩
  let v := LinearMap.adjoint L u
  let b := -inner ℝ u (X j)-inner ℝ v (centroid K)
  have rule (z) : aff b v z = -inner ℝ u (X j)+inner ℝ u (view K L z) := by
    have f : inner ℝ u (view K L z) = inner ℝ v (z-centroid K) :=
      (LinearMap.adjoint_inner_left L (z-centroid K) u).symm
    rw [f,inner_sub_right,aff];unfold b;ring
  have pos (z) (hz : z ∈ K) : 0 ≤ aff b v z := by
    rw [rule]
    have ok (t) : 0 ≤ aff (-inner ℝ u (X j)) u (X t) := by
      rw [aff];linarith only [low t (Finset.mem_univ _)]
    exact affHull ok _ (by rw [same];exact ⟨z,hz,rfl⟩)
  have e : X i ∈ view K L '' K := by
    rw [← same]; exact subset_convexHull ℝ _ (mem_range_self _)
  obtain ⟨z,hz,eq⟩ := e
  have bound := onePoint h pos hz
  rw [rule,rule,eq,view,sub_self,map_zero,inner_zero_right] at bound
  exact ⟨j,by linarith only [bound]⟩

theorem imageRoot (h : Body K) (same : hull X = view K L '' K)
    (nz : L ≠ 0) (rad : radii X r) : X r ≠ 0 := by
  intro z
  have only : hull X ⊆ {(0:E)} := by
    refine convexHull_min ?_ (convex_singleton _)
    rintro _ ⟨i,rfl⟩
    have e := rad i
    rw [z,norm_zero,norm_le_zero_iff] at e
    exact e
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.inside)
  apply nz
  apply LinearMap.ext
  intro v
  let t := ε/(‖v‖+1)
  have tp : 0 < t := by unfold t;positivity
  let y := t • v + centroid K
  have inside : y ∈ K := by
    apply ball
    rw [Metric.mem_ball,dist_eq_norm,show y = t • v + centroid K from rfl,add_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    have eq : t*(‖v‖+1)=ε := div_mul_cancel₀ _ (by positivity)
    linarith only [tp,eq]
  have e : view K L y = 0 := only (by rw [same];exact ⟨y,inside,rfl⟩)
  rw [view,show y=t • v+centroid K from rfl,add_sub_cancel_right,map_smul,
    smul_eq_zero,or_iff_right tp.ne'] at e
  exact e

end V13.Arc
#print axioms V13.Arc.supportOfImage
#print axioms V13.Arc.imageRoot
