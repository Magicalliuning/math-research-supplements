import ShortCover
import ShortFrame

/-! From the full solid to the checked short-walk obstruction.
The observation is arbitrary. The measure is always the spatial one. -/
open V13.Shell V13.Separation V13.FanCover Set
noncomputable section
namespace V13.ShortFan

variable {ι : Type} {X : ι → E} {r m : ι} {F : Axes}
  {x y : ℝ} {l : Plane} {K : Set E} {L : E →ₗ[ℝ] E}

theorem bothHeight (root : F.R = X r) (a : F.vec x y = (S:ℝ) • X m)
    (cov : ∀ i, walk X r i 2 ∨ walk X m i 3)
    (first : safe F 2 l S 0) (last : safe F 3 l x y) (i : ι) :
    0 ≤ F.height l (X i) := by
  rcases cov i with h|h
  · exact heightPath first ((rootVec F).trans (by rw [root])) h
  exact heightPath last a h

theorem upperBoth (root : F.R = X r) (a : F.vec x y = (S:ℝ) • X m)
    (lo : V13.Separation.support X 0) (valid : ∀ i, 0 ≤ F.height l (X i)) :
    (l.2.1:ℝ) ≤ 3*l.1 ∧ (l.2.1:ℝ)*x+l.2.2*y ≤ 3*l.1*(S:ℝ) := by
  have p := sq_pos_of_pos (norm_pos_iff.mpr F.nz)
  have b (i) : inner ℝ (F.normDir l) (X i) ≤ 3*l.1*‖F.R‖^2 := by
    obtain ⟨j,h⟩ := lo (F.normDir l) i
    have g := valid j
    rw [Axes.height,aff] at g
    linarith only [h,g]
  constructor
  · have h := b r
    rw [← root,Axes.normDir,Axes.vec,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm,F.ort,
      mul_zero,add_zero] at h
    exact (mul_le_mul_iff_left₀ p).mp h
  apply (mul_le_mul_iff_left₀ p).mp
  linarith only [atMark l a,mul_le_mul_of_nonneg_left (b m) posS.le]

theorem realizeState (h : Body K) (same : hull X = view K L '' K)
    (lo : V13.Separation.support X 0) (p : walk X r m 2)
    (cov : ∀ i, walk X r i 2 ∨ walk X m i 3)
    (root : F.R = X r) (a : F.vec x y = (S:ℝ) • X m) : Nonempty (State F x y) := by
  have pos := sq_pos_of_pos (norm_pos_iff.mpr F.nz)
  have bd (z) (hz : z ∈ K) : ‖view K L z‖ ≤ ‖F.R‖ := by
    have ball : hull X ⊆ Metric.closedBall (0:E) ‖F.R‖ := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨i,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right,root]
      rcases cov i with w|w
      · simpa only [sub_zero] using walkRadius w
      simpa only [sub_zero] using (walkRadius w).trans (walkRadius p)
    have q := ball (show view K L z ∈ hull X by rw [same];exact ⟨z,hz,rfl⟩)
    simpa only [Metric.mem_closedBall,dist_zero_right] using q
  let C := viewChart h L F.nz F.eq bd
  have fx (z) : C.x z = inner ℝ F.R (view K L z)/‖F.R‖^2 := by
    change coord (centroid K) F.R (LinearMap.adjoint L F.R) z = _
    rw [coord,LinearMap.adjoint_inner_left];rfl
  have fy (z) : C.y z = inner ℝ F.V (view K L z)/‖F.R‖^2 := by
    change coord (centroid K) F.R (LinearMap.adjoint L F.V) z = _
    rw [coord,LinearMap.adjoint_inner_left];rfl
  have inK (i) : X i ∈ view K L '' K := by
    rw [← same]
    exact subset_convexHull ℝ _ (mem_range_self _)
  obtain ⟨z,hz,ez⟩ := inK r
  obtain ⟨u,hu,eu⟩ := inK m
  have rx : C.x z = 1 := by rw [fx,ez,← root,real_inner_self_eq_norm_sq,div_self pos.ne']
  have ry : C.y z = 0 := by rw [fy,ez,← root,real_inner_comm,F.ort,zero_div]
  have gx : C.x (centroid K)=0 := by rw [fx,view,sub_self,map_zero,inner_zero_right,zero_div]
  have gy : C.y (centroid K)=0 := by rw [fy,view,sub_self,map_zero,inner_zero_right,zero_div]
  have ux : C.x u=x/S := by
    have e := atMark (0,1,0) a
    norm_num [Axes.normDir,Axes.vec] at e
    rw [fx,eu,div_eq_div_iff pos.ne' posS.ne',mul_comm]
    exact e
  have uy : C.y u=y/S := by
    have e := atMark (0,0,1) a
    norm_num [Axes.normDir,Axes.vec] at e
    rw [fy,eu,div_eq_div_iff pos.ne' posS.ne',mul_comm]
    exact e
  refine ⟨⟨K,h,C,⟨z,hz,by rw [rx];norm_num,by rw [ry];norm_num⟩,?_,?_,?_⟩⟩
  · intro i j e
    apply force h hz hu rx ry gx gy
    rwa [ux,uy]
  · intro l v
    exact markFits (K:=hull X) (by rw [root];exact p) a v
  intro l v w
  have good := bothHeight root a cov v w
  refine ⟨?_,upperBoth root a lo good⟩
  intro t ht
  have mem : view K L t ∈ hull X := by rw [same];exact ⟨t,ht,rfl⟩
  have q := affHull (v:=X) (b:=(l.1:ℝ)*‖F.R‖^2) (u:=F.normDir l) good _ mem
  rw [aff,Axes.normDir,Axes.vec,inner_add_left,real_inner_smul_left,real_inner_smul_left] at q
  rw [value,fx,fy]
  have e := div_nonneg q pos.le
  rw [add_div,mul_div_cancel_right₀ _ pos.ne',add_div,mul_div_assoc,mul_div_assoc] at e
  rwa [add_assoc]

theorem escape (h : Body K) (same : hull X = view K L '' K)
    (nz : X r ≠ 0) (lo : V13.Separation.support X 0) (p : walk X r m 2) :
    ∃ i, ¬walk X r i 2 ∧ ¬walk X m i 3 := by
  by_contra! bad
  have cov (i) : walk X r i 2 ∨ walk X m i 3 := or_iff_not_imp_left.mpr (bad i)
  have le : ‖X m‖ ≤ ‖X r‖ := by simpa only [sub_zero] using walkRadius p
  obtain ⟨F,x,y,root,a,ok⟩ := axesOf nz le (offAxis nz lo p cov)
  obtain ⟨model⟩ := realizeState h same lo p cov root a
  exact allClosed _ _ _ ok model

end V13.ShortFan
#check V13.ShortFan.escape
#print axioms V13.ShortFan.bothHeight
#print axioms V13.ShortFan.upperBoth
#print axioms V13.ShortFan.realizeState
#print axioms V13.ShortFan.escape
