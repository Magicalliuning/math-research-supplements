import PhysicalBounds

namespace Ambient
open Shadow Chord MeasureTheory
noncomputable section

/-- The metric definition on the actual boundary. -/
def unstable (K : Set E) (g x : E) : Prop :=
  x ∈ frontier K ∧ ∃ ε : ℝ, 0<ε ∧
    ∀ y ∈ frontier K, y≠x → dist y x < ε → ‖y-g‖ < ‖x-g‖

theorem touchesBoundary {K : Set E} {g x : E} (h : touch K g x) :
    x ∈ frontier K := by
  refine ⟨subset_closure h.1,?_⟩
  intro inside
  obtain ⟨ε,hε,B⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  obtain ⟨y,ne⟩ := exists_ne (0 : E)
  have n := norm_pos_iff.mpr ne
  let u := (ε/2/‖y‖) • y
  have a : ‖u‖=ε/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ n.ne']
  have b : u≠0 := norm_pos_iff.mp (by rw [a];positivity)
  have c : x+u ∈ K := B (by rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,a];linarith)
  have d : x-u ∈ K := B (by
    rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,a]
    linarith)
  have m := h.2 _ c (by simpa using b)
  have p := h.2 _ d (by simpa using b)
  rw [add_sub_cancel_left] at m
  rw [sub_right_comm,sub_self,zero_sub,inner_neg_right] at p
  linarith

def margin (g x : E) (c : ℝ) (y : E) :=
  inner ℝ (x-g) (y-x) ≤ -(c*‖y-x‖)

theorem finiteMargin {S : Set E} (fin : S.Finite) (g x : E)
    (strict : ∀ y ∈ S, y≠x → inner ℝ (x-g) (y-x)<0) :
    ∃ c : ℝ, 0<c ∧ ∀ y ∈ S, margin g x c y := by
  induction S,fin using Set.Finite.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert y S _ _ ih =>
    obtain ⟨c,hc,H⟩ := ih fun z hz => strict z (Set.mem_insert_of_mem _ hz)
    by_cases e : y=x
    · subst y
      refine ⟨c,hc,?_⟩
      rintro _ (rfl|h)
      · simp [margin]
      exact H _ h
    have neg := strict y (Set.mem_insert y S) e
    have pos := norm_sub_pos_iff.mpr e
    let d := -inner ℝ (x-g) (y-x)/‖y-x‖
    refine ⟨min c d,lt_min hc (div_pos (neg_pos.mpr neg) pos),?_⟩
    rintro z (rfl|h)
    · have a := (le_div_iff₀ pos).mp (min_le_right c d)
      unfold margin
      linarith only [a]
    exact (H _ h).trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (norm_nonneg _)))

theorem marginHull (g x : E) {c : ℝ} (hc : 0<c) :
    Convex ℝ {y | margin g x c y} := by
  intro y hy z hz a b ha hb ab
  change margin g x c y at hy
  change margin g x c z at hz
  change margin g x c _
  unfold margin at *
  rw [affineScore g x y z ab]
  have e : a • y + b • z-x = a • (y-x) + b • (z-x) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ab,one_smul]
  have q := norm_add_le (a • (y-x)) (b • (z-x))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg hb,← e] at q
  linarith only [mul_le_mul_of_nonneg_left q hc.le,mul_le_mul_of_nonneg_left hy ha,
    mul_le_mul_of_nonneg_left hz hb]

theorem strictMaximum {S : Set E} (fin : S.Finite) {g x : E}
    (h : touch (convexHull ℝ S) g x) : unstable (convexHull ℝ S) g x := by
  obtain ⟨c,hc,m⟩ := finiteMargin fin g x ((touchHull _ _ _).mp h).2
  refine ⟨touchesBoundary h,2*c,by positivity,?_⟩
  intro y hy ne near
  have Y : y ∈ convexHull ℝ S := (fin.isCompact_convexHull ℝ).isClosed.closure_subset hy.1
  have p : margin g x c y := convexHull_min (fun z hz => m z hz) (marginHull g x hc) Y
  have e : ‖y-g‖^2 = ‖x-g‖^2 + 2*inner ℝ (x-g) (y-x)+‖y-x‖^2 := by
    rw [← norm_add_sq_real,show x-g+(y-x)=y-g by abel]
  rw [dist_eq_norm] at near
  unfold margin at p
  have d := mul_lt_mul_of_pos_right near (norm_sub_pos_iff.mpr ne)
  have small : ‖y-g‖^2 < ‖x-g‖^2 := by linarith only [d,p,e]
  exact lt_of_not_ge (fun ge => small.not_ge (pow_le_pow_left₀ (norm_nonneg _) ge 2))

end
end Ambient
