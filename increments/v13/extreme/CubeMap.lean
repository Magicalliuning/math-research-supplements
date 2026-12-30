import Through

/-! A rational map with no poles sends the entire cube to the closed ball
and covers that ball, including its boundary. -/
noncomputable section
namespace V13.Orbit.Motion

def ballMap (x : E) := (2 / (1+‖x‖^2) : ℝ) • x

theorem mapsBall (x : E) : ‖ballMap x‖ ≤ 1 := by
  have h : (0:ℝ) < 1+‖x‖^2 := by positivity
  rw [ballMap,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2/(1+‖x‖^2)),
    div_mul_eq_mul_div,div_le_iff₀ h]
  linarith only [sq_nonneg (‖x‖-1)]

theorem onRim (x : E) : ‖ballMap x‖ = 1 ↔ ‖x‖=1 := by
  have h : (0:ℝ) < 1+‖x‖^2 := by positivity
  rw [ballMap,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2/(1+‖x‖^2)),
    div_mul_eq_mul_div,div_eq_iff h.ne']
  constructor
  · intro e
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [e] : (‖x‖-1)^2=0))
  intro e
  rw [e];norm_num

theorem allBall {u : E} (h : ‖u‖ ≤ 1) :
    ∃ x : E, (∀ j, |x j| ≤ 1) ∧ ballMap x=u := by
  let t := Real.sqrt (1-‖u‖^2)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have eq : t^2 = 1-‖u‖^2 := Real.sq_sqrt
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg u) h))
  let d := 1+t
  have dp : 0 < d := by unfold d;positivity
  let x := d⁻¹ • u
  have nx : ‖x‖ = d⁻¹*‖u‖ := by
    rw [show x=d⁻¹ • u by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp)]
  have small : ‖x‖ ≤ 1 := by
    rw [nx,inv_mul_le_iff₀ dp,mul_one]
    unfold d;linarith only [h,t0]
  have s : 2/(1+‖x‖^2) = d := by
    rw [div_eq_iff (by positivity : (1:ℝ)+‖x‖^2≠0),nx]
    field_simp
    unfold d
    linarith only [eq]
  refine ⟨x,fun j => ?_,?_⟩
  · have b := abs_real_inner_le_norm (axis j) x
    change |inner ℝ (EuclideanSpace.single j 1) x| ≤ ‖EuclideanSpace.single j (1:ℝ)‖*‖x‖ at b
    rw [EuclideanSpace.inner_single_left] at b
    simpa using b.trans (by simpa using small : ‖EuclideanSpace.single j (1:ℝ)‖*‖x‖ ≤ 1)
  rw [ballMap,s]
  exact smul_inv_smul₀ dp.ne' _

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.mapsBall
#print axioms V13.Orbit.Motion.onRim
#print axioms V13.Orbit.Motion.allBall
