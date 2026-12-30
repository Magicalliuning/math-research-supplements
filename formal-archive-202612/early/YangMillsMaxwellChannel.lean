import YangMillsFiniteShift

namespace YangMillsMaxwellChannel
open Filter
open scoped Topology
noncomputable section

/-- Two free massless momenta have spatial coordinates (s/2, ±t/2, 0)
and the same energy. Both transverse polarizations can point in direction 3. -/
def singleEnergy (s t : ℝ) := Real.sqrt (s^2+t^2)/2

theorem on_shell (s t : ℝ) : (singleEnergy s t)^2=(s/2)^2+(t/2)^2 := by
  unfold singleEnergy
  nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))]

/-- For equal unit transverse polarizations orthogonal to both momenta,
the contraction of the two linearized field strengths is -2 k·l. -/
theorem contraction (s t : ℝ) :
    -2*((singleEnergy s t)^2-((s/2)^2+(t/2)*(-t/2))) = -t^2 := by
  rw [on_shell]; ring

theorem normalized_limit :
    Tendsto (fun t : ℝ => Real.exp (-(2*singleEnergy (Real.pi/2) t))*(1-Real.cos (Real.pi/2)))
      (𝓝[>] 0) (𝓝 (Real.exp (-(Real.pi/2)))) := by
  have cont : Continuous (fun t : ℝ => Real.exp (-(2*singleEnergy (Real.pi/2) t))*(1-Real.cos (Real.pi/2))) := by
    unfold singleEnergy; fun_prop
  have h := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have cancel : 2*(Real.pi/2/2)=Real.pi/2 := by ring
  simpa [singleEnergy,Real.sqrt_sq (Real.pi_div_two_pos.le),cancel] using h

end
end YangMillsMaxwellChannel
