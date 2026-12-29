import Optimum
open Filter Set Topology
noncomputable section
namespace V13.Orbit
variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

def deform (u : E) (a b t : ℝ) : End3 :=
  ((1-t*b) • Cut.rankOne u ((t*a) • u)).toContinuousLinearMap

theorem detDeform (u : E) (a b t : ℝ) :
    (deform u a b t).det = (1-t*b)^3 * (1+t*a*‖u‖^2) := by
  rw [deform,LinearMap.det_toContinuousLinearMap,LinearMap.det_smul,Cut.detRank,
    real_inner_smul_right,real_inner_self_eq_norm_sq,finrank_euclideanSpace_fin]

theorem dotDeform (u : E) (a b t : ℝ) (x y : E) :
    inner ℝ (deform u a b t x) (deform u a b t y) =
    (1-t*b)^2 * (inner ℝ x y + t*a*(2+t*a*‖u‖^2)*(inner ℝ u x*inner ℝ u y)) := by
  change inner ℝ ((1-t*b) • (x+inner ℝ u x • (t*a) • u))
    ((1-t*b) • (y+inner ℝ u y • (t*a) • u)) = _
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm u x]
  ring

theorem normDeform (u : E) (a b t : ℝ) (x : E) :
    ‖deform u a b t x‖^2 =
    (1-t*b)^2 * (‖x‖^2 + t*a*(2+t*a*‖u‖^2)*(inner ℝ u x)^2) := by
  simpa only [real_inner_self_eq_norm_sq,← sq] using dotDeform u a b t x x

omit [Fintype ι] in
theorem scoreDeform (v : ι → E) (p : ι → ι) (u : E) (a b t : ℝ) (i : ι) :
    score v p (deform u a b t) i =
    (1-t*b)^2 * (slack v p i - t*(2+t*a*‖u‖^2)*(a*loss v p u i)) := by
  rw [score,dotDeform,slack,loss,show v i - v (p i) = -(v (p i)-v i) by abel,inner_neg_right]
  ring

theorem soon {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (lt : f 0 < g 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < g t :=
  (hf.continuousAt.eventually_lt hg.continuousAt lt).filter_mono nhdsWithin_le_nhds

theorem detSoon (u : E) {a b : ℝ} (pos : 3*b < a*‖u‖^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < (deform u a b t).det := by
  have z := soon (f:=fun _ => (0:ℝ)) (g:=fun t =>
    -3*b+3*t*b^2-t^2*b^3+(1-t*b)^3*a*‖u‖^2)
    continuous_const (by fun_prop) (by simp;linarith)
  filter_upwards [self_mem_nhdsWithin,z] with t ht hz
  change 0 < t at ht
  rw [detDeform]
  linarith only [mul_pos ht hz]

theorem rootSoon (u x : E) {a b : ℝ} (less : a*(inner ℝ u x)^2 < b*‖x‖^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖deform u a b t x‖ ≤ ‖x‖ := by
  have z := soon (g:=fun _ => (0:ℝ)) (f:=fun t =>
    (-2*b+t*b^2)*‖x‖^2+(1-t*b)^2*a*(2+t*a*‖u‖^2)*(inner ℝ u x)^2)
    (by fun_prop) continuous_const (by simp;linarith)
  filter_upwards [self_mem_nhdsWithin,z] with t ht hz
  change 0 < t at ht
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [normDeform]
  linarith only [mul_neg_of_pos_of_neg ht hz]

end V13.Orbit
