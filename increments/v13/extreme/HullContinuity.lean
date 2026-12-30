import Through
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Continuity of unnormalized moments under arbitrary changes in a fixed
number of generating points. No assumption on dimension is made at
the limit, where the measure can vanish.
-/
open Set Metric Filter MeasureTheory Topology
noncomputable section
namespace V13.Orbit.Motion
variable {ι : Type} [Fintype ι] {v : ι → E} {x : E}

theorem hullCompact (v : ι → E) : IsCompact (hull v) :=
  (finite_range v).isCompact_convexHull ℝ

theorem hullOut (h : x ∉ hull v) : ∀ᶠ w in 𝓝 v, x ∉ hull w := by
  obtain ⟨f,t,le,gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (hullCompact v).isClosed h
  have all : ∀ᶠ w in 𝓝 v, ∀ i, f (w i) < t := by
    rw [eventually_all]
    intro i
    exact (f.continuous.comp (continuous_apply i)).continuousAt.eventually_lt
      continuousAt_const (le _ (subset_convexHull ℝ _ (mem_range_self i)))
  filter_upwards [all] with w hw hx
  have sub : range w ⊆ {z | f z < t} := by rintro _ ⟨i,rfl⟩;exact hw i
  exact gt.not_ge (le_of_lt (convexHull_min sub (convex_halfSpace_lt f.toLinearMap.isLinear t) hx))

omit [Fintype ι] in
theorem ballDirection (u : E) {δ : ℝ} (p : 0 < δ) :
    ∃ y : E, ‖y‖ ≤ δ ∧ inner ℝ u y = δ*‖u‖ := by
  by_cases e : u=0
  · exact ⟨0,by simpa using p.le,by simp [e]⟩
  have np := norm_pos_iff.mpr e
  refine ⟨(δ/‖u‖) • u,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos p np),div_mul_cancel₀ _ np.ne']
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,div_mul_cancel₀ _ np.ne']

theorem hullIn (h : x ∈ interior (hull v)) : ∀ᶠ w in 𝓝 v, x ∈ hull w := by
  obtain ⟨δ,p,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have all : ∀ᶠ w in 𝓝 v, ∀ i, ‖v i-w i‖ < δ := by
    rw [eventually_all]
    intro i
    have c : Continuous (fun w : ι → E => ‖v i-w i‖) := by fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (by simpa using p)
  filter_upwards [all] with w hw
  by_contra out
  obtain ⟨f,t,le,gt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (hullCompact w).isClosed out
  let u := (InnerProductSpace.toDual ℝ E).symm f
  have read (z) : inner ℝ u z=f z := InnerProductSpace.toDual_symm_apply
  obtain ⟨y,small,hit⟩ := ballDirection u p
  have vsub : range v ⊆ {z | f z < f (x+y)} := by
    rintro _ ⟨i,rfl⟩
    have ub := (le_abs_self _).trans ((abs_real_inner_le_norm u (v i-w i)).trans
      (mul_le_mul_of_nonneg_left (hw i).le (norm_nonneg u)))
    rw [read,map_sub] at ub
    rw [read] at hit
    have down := le _ (subset_convexHull ℝ _ (mem_range_self i))
    change f (v i) < f (x+y)
    rw [map_add]
    linarith only [hit,down,gt,ub]
  have xy : x+y ∈ hull v := sub (by rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left])
  exact lt_irrefl (f (x+y)) (convexHull_min vsub (convex_halfSpace_lt f.toLinearMap.isLinear _) xy)

theorem stableMembership (h : x ∉ frontier (hull v)) :
    ∀ᶠ w in 𝓝 v, (x ∈ hull w ↔ x ∈ hull v) := by
  by_cases m : x ∈ hull v
  · have inside : x ∈ interior (hull v) := by
      by_contra out
      exact h ⟨subset_closure m,out⟩
    exact (hullIn inside).mono fun _ hw => iff_of_true hw m
  exact (hullOut m).mono fun _ hw => iff_of_false hw m

theorem hullIntegral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Continuous f) : Continuous (fun w : ι → E => ∫ x in hull w, f x) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let B := Metric.closedBall (0:E) (‖v‖+1)
  have cB : IsCompact B := isCompact_closedBall _ _
  let G := fun (w : ι → E) => (hull w).indicator f
  have integral (w : ι → E) : (∫ x, G w x) = ∫ x in hull w, f x :=
    integral_indicator (hullCompact w).measurableSet
  have inBall : ∀ᶠ w in 𝓝 v, hull w ⊆ B := by
    have e : ∀ᶠ w in 𝓝 v, ‖w‖ < ‖v‖+1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [e] with w le
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_pi_norm w i).trans le.le
  have lim : Tendsto (fun w => ∫ x, G w x) (𝓝 v) (𝓝 (∫ x, G v x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (B.indicator (fun x => ‖f x‖))
    · exact Eventually.of_forall fun w => hf.aestronglyMeasurable.indicator
        (hullCompact w).measurableSet
    · filter_upwards [inBall] with w sub
      exact ae_of_all _ fun x => by
        by_cases y : x ∈ hull w
        · simp [G,y,sub y]
        rw [show G w x = 0 from Set.indicator_of_notMem y _,norm_zero]
        exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    · exact (hf.norm.continuousOn.integrableOn_compact cB).integrable_indicator cB.measurableSet
    have null : ∀ᵐ x ∂volume, x ∉ frontier (hull v) :=
      (ae_iff.mpr (by simpa [hull] using (convex_convexHull ℝ (range v)).addHaar_frontier volume))
    filter_upwards [null] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [stableMembership hx] with w hw
    by_cases y : x ∈ hull v
    · simp [G,y,hw.mpr y]
    simp [G,y,mt hw.mp y]
  simp only [integral] at lim
  exact lim

theorem continuousMass : Continuous (fun w : ι → E => mass (hull w)) := by
  simpa only [mass,setIntegral_const,smul_eq_mul,mul_one] using
    (hullIntegral (ι:=ι) (fun _ => (1:ℝ)) continuous_const)

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.stableMembership
#print axioms V13.Orbit.Motion.hullIntegral
#print axioms V13.Orbit.Motion.continuousMass
