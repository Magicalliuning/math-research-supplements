import ArcScene
import ShortBridge
import ShortPath

/-!
A path of d prescribed steps with one early and one late region.
The dimension of the observed hull can be smaller than three.
-/
open V13.ShortFan V13.Shell V13.FanCover V13.Separation Set
noncomputable section
namespace V13.Arc

variable {ι : Type} {X : ι → E} {r : ι} {p : ι → ι} {A : ℕ → ι}
  {d s k : ℕ} {F : Axes} {x y : ℝ} {K : Set E} {L : E →ₗ[ℝ] E}

structure Span (X : ι → E) (r : ι) (A : ℕ → ι) (d s k : ℕ) : Prop where
  start : A 0 = r
  step : ∀ i, i < d → canStep (X (A i)) (X (A (i+1)))
  covered : ∀ i, walk X r i s ∨ (∃ j, s < j ∧ j < d ∧ A j=i) ∨ walk X (A d) i k

theorem Span.chain (h : Span X r A d s k) {j : ℕ} (le : j ≤ d) : walk X r (A j) j := by
  induction j with
  | zero => rw [h.start];exact self _ _ _
  | succ j ih =>
    apply Shell.append (ih (by omega)) (subset_convexHull ℝ _ (mem_range_self _))
    simp only [sub_zero]
    exact h.step _ le

theorem Span.off (h : Span X r A d s 3) (nz : X r ≠ 0)
    (low : V13.Separation.support X 0) (dp : 0 < d) (dd : d ≤ 4) (sm : s ≤ 3) :
    0 < ‖sideways (X r) (X (A d))‖ := by
  obtain ⟨i,le⟩ := low (X r) r
  rw [real_inner_self_eq_norm_sq] at le
  have hit : ‖X r‖^2 ≤ -3*inner ℝ (X r) (X i) := by linarith only [le]
  have no (w : walk X r i 3) : False := by
    linarith only [hit,threeAxial w,sq_pos_of_pos (norm_pos_iff.mpr nz)]
  rcases h.covered i with w|⟨j,_,lt,e⟩|w
  · exact (no (Walk.pad w sm)).elim
  · subst i
    exact (no (Walk.pad (h.chain lt.le) (by omega))).elim
  have edge := h.step (d-1) (by omega)
  rw [show d-1+1=d by omega] at edge
  exact (div_pos (norm_pos_iff.mpr nz) (by norm_num : (0:ℝ)<36)).trans_le
    (transverse nz (Walk.pad (h.chain (Nat.sub_le d 1)) (by omega)) edge w hit)

theorem Span.plane {l : Plane} (h : Span X r A d s k) (root : F.R = X r)
    (a : F.vec x y = (S:ℝ) • X (A d))
    (first : safe F s l S 0) (mid : ∀ j, s < j → j < d → 0 ≤ F.height l (X (A j)))
    (last : safe F k l x y) (i : ι) : 0 ≤ F.height l (X i) := by
  rcases h.covered i with w|⟨j,gt,lt,rfl⟩|w
  · exact heightPath first ((rootVec F).trans (by rw [root])) w
  · exact mid j gt lt
  exact heightPath last a w

theorem Span.realize (h : Span X r A d s k) (body : Body K)
    (same : hull X = view K L '' K) (low : V13.Separation.support X 0)
    (rad : radii X r) (root : F.R = X r) (a : F.vec x y = (S:ℝ) • X (A d)) :
    ∃ D : Scene d s k, D.F = F ∧ D.A = X ∘ A ∧ D.x = x ∧ D.y = y := by
  have bd (z) (hz : z ∈ K) : ‖view K L z‖ ≤ ‖F.R‖ := by
    have ball : hull X ⊆ Metric.closedBall (0:E) ‖F.R‖ := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨i,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right,root]
      exact rad i
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      ball (show view K L z ∈ hull X by rw [same];exact ⟨z,hz,rfl⟩)
  let C := viewChart body L F.nz F.eq bd
  have fx (z) : C.x z = inner ℝ F.R (view K L z)/‖F.R‖^2 := by
    change coord (centroid K) F.R (LinearMap.adjoint L F.R) z = _
    rw [coord,LinearMap.adjoint_inner_left];rfl
  have fy (z) : C.y z = inner ℝ F.V (view K L z)/‖F.R‖^2 := by
    change coord (centroid K) F.R (LinearMap.adjoint L F.V) z = _
    rw [coord,LinearMap.adjoint_inner_left];rfl
  have gx : C.x (centroid K)=0 := by rw [fx,view,sub_self,map_zero,inner_zero_right,zero_div]
  have gy : C.y (centroid K)=0 := by rw [fy,view,sub_self,map_zero,inner_zero_right,zero_div]
  refine ⟨⟨F,X ∘ A,x,y,?_,h.step,a,K,body,C,gx,gy,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [Function.comp_apply,h.start,root]
  · intro i _
    have mem : X (A i) ∈ view K L '' K := by
      rw [← same];exact subset_convexHull ℝ _ (mem_range_self _)
    obtain ⟨z,hz,e⟩ := mem
    exact ⟨z,hz,by rw [fx,e];rfl,by rw [fy,e];rfl⟩
  intro l first mid last
  have good := h.plane root a first mid last
  constructor
  · intro t ht
    have mem : view K L t ∈ hull X := by rw [same];exact ⟨t,ht,rfl⟩
    have q := affHull (v:=X) (b:=(l.1:ℝ)*‖F.R‖^2) (u:=F.normDir l) good _ mem
    rw [aff,Axes.normDir,Axes.vec,inner_add_left,real_inner_smul_left,real_inner_smul_left] at q
    rw [Shell.value,fx,fy]
    have e := div_nonneg q (sq_nonneg ‖F.R‖)
    rw [add_div,mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr F.nz)).ne',
      add_div,mul_div_assoc,mul_div_assoc] at e
    rwa [add_assoc]
  intro i _
  obtain ⟨j,le⟩ := low (F.normDir l) (A i)
  have v := good j
  rw [Axes.height,aff] at v
  rw [Function.comp_apply]
  linarith only [le,v]

theorem rejectSpan (h : Span X r A d s 3) (body : Body K) (same : hull X = view K L '' K)
    (nz : X r ≠ 0) (low : V13.Separation.support X 0) (rad : radii X r)
    (dp : 0 < d) (dd : d ≤ 4) (sm : s ≤ 3) (verified : EmptyCell d s 3 domain) : False := by
  obtain ⟨F,x,y,root,a,ok⟩ := axesOf nz (rad (A d)) (h.off nz low dp dd sm)
  obtain ⟨D,_,_,dx,dy⟩ := h.realize body same low rad root a
  exact verified D (by rw [dx,dy];exact ok)

theorem fromArms {depth : ι → ℕ} (hd : depthLaw r p depth)
    (ok : V13.Separation.allowed X r p) {u v : ι} (long : depth u=d+k) (short : depth v ≤ s)
    (all : ∀ i, (∃ j ≤ depth u, p^[j] u=i) ∨ (∃ j ≤ depth v, p^[j] v=i)) :
    Span X r (axisLabel p u (depth u)) d s k := by
  let B := axisLabel p u (depth u)
  have root : B 0 = r := by simpa [B,axisLabel] using hd.reaches u
  refine ⟨root,?_,?_⟩
  · intro j lt
    have cmp := between hd ok u (a:=j) (b:=j+1) (by omega) (by omega)
    rw [show j+1-j=1 by omega] at cmp
    exact oneComparison cmp
  intro i
  by_cases near : depth i ≤ s
  · exact Or.inl (reachesRoot hd ok near)
  right
  rcases all i with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · have rank := hd.iter hj
    have eq : B (depth u-j) = p^[j] u := by
      unfold B axisLabel
      rw [show depth u-(depth u-j)=j by omega]
    rcases lt_or_ge (depth u-j) d with lt|le
    · exact Or.inl ⟨_,by omega,lt,eq⟩
    right
    have w : walk X (B d) (B (depth u-j)) (depth u-j-d) :=
      between hd ok u le (Nat.sub_le _ _)
    rw [eq] at w
    exact Walk.pad w (by omega)
  have := hd.iter hj
  omega

end V13.Arc
#print axioms V13.Arc.Span.off
#print axioms V13.Arc.Span.realize
#print axioms V13.Arc.rejectSpan
#print axioms V13.Arc.fromArms
