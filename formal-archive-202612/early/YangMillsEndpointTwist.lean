import YangMillsPeriodicForce

namespace YangMillsEndpointTwist
open MeasureTheory Finset Set
noncomputable section

/-- The two transverse spatial directions on a slice give exactly
four incidences per parallel edge, including across the periodic seam. -/
theorem parallel_faces {X : Type*} [AddGroup X] [Fintype X] (a : X → ℝ) (d : Fin 2 → X) :
    ∑ j : Fin 2, ∑ x, ((a x+a (x+d j))/2)^2 ≤ 2*∑ x, a x^2 := by
  have shift (u : X) : ∑ x, a (x+u)^2 = ∑ x, a x^2 :=
    Equiv.sum_comp (Equiv.addRight u) (fun x => a x^2)
  have one (j : Fin 2) : ∑ x, ((a x+a (x+d j))/2)^2 ≤ ∑ x, a x^2 := by
    calc
      _ ≤ ∑ x, (a x^2+a (x+d j)^2)/2 := Finset.sum_le_sum fun x _ => YangMillsPeriodicForce.half_pair _ _
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib,shift]; ring
  exact (Finset.sum_le_sum (fun j _ => one j)).trans_eq (by simp)

theorem temporal_faces {X : Type*} [Fintype X] (a : X → ℝ) (shift : X ≃ X) :
    ∑ x, ((a x + a (shift x))/2)^2 ≤ ∑ x, a x^2 := by
  calc
    _ ≤ ∑ x, (a x^2 + a (shift x)^2)/2 := Finset.sum_le_sum fun x _ => YangMillsPeriodicForce.half_pair _ _
    _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib,shift.sum_comp (fun x => a x^2)]; ring

/-- Global lower Taylor bound for a log density evaluated along both
endpoint flows. The random speed penalty is constant on this path. -/
theorem lower_parabola (L d dd : ℝ → ℝ) (K : ℝ)
    (h : ∀ s, HasDerivAt L (d s) s) (h' : ∀ s, HasDerivAt d (dd s) s)
    (curv : ∀ s, -K ≤ dd s) (s : ℝ) : L 0 + s*d 0 - K*s^2/2 ≤ L s := by
  let g (t : ℝ) := L t + K*t^2/2
  let g' (t : ℝ) := d t + K*t
  have dg (t : ℝ) : HasDerivAt g (g' t) t := by
    unfold g g'
    convert! (h t).add ((((hasDerivAt_id t).pow 2).const_mul K).div_const 2) using 1
    simp
    ring
  have dg' (t : ℝ) : HasDerivAt g' (dd t+K) t := by
    simpa only [g',Pi.add_def,id_eq,mul_one] using (h' t).add ((hasDerivAt_id t).const_mul K)
  have cv : ConvexOn ℝ univ g := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ => (dg t).continuousAt.continuousWithinAt)
    (fun t _ => (dg t).hasDerivWithinAt) (fun t _ => (dg' t).hasDerivWithinAt)
    (fun t _ => by linarith [curv t])
  rcases lt_trichotomy 0 s with pos|eq|neg
  · have q := cv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ s) pos (dg 0)
    rw [slope_def_field] at q
    simp only [sub_zero] at q
    have z := (le_div_iff₀ pos).mp q
    dsimp [g,g'] at z
    linarith
  · subst s; simp
  · have q := cv.slope_le_of_hasDerivAt (mem_univ s) (mem_univ 0) neg (dg 0)
    rw [slope_def_field] at q
    have z := (div_le_iff₀ (sub_pos.mpr neg)).mp q
    dsimp [g,g'] at z
    linarith

end
end YangMillsEndpointTwist
