import YangMillsGibbs

namespace YangMillsPlaquette
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private def shift (y : Site l) : Configuration g l ≃ᵐ Configuration g l :=
  MeasurableEquiv.piCongrLeft (fun _ : Edge l => g.image)
    ((Equiv.addRight y).prodCongr (Equiv.refl Axis)).symm

private theorem shift_cost (U : Configuration g l) (y : Site l) (p : Face l) :
    cost (shift y U) p = cost U (p.1+y,p.2) := by
  have hs (x : Site l) (i : Axis) : shift y U (x,i) = U (x+y,i) := by
    let e := (Equiv.addRight y).prodCongr (Equiv.refl Axis)
    change MeasurableEquiv.piCongrLeft (fun _ : Edge l => g.image) e.symm U (x,i) = U (e (x,i))
    simpa only [Equiv.symm_apply_apply] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Edge l => g.image) e.symm U (e (x,i)))
  unfold cost plaquette
  dsimp only
  simp only [hs, add_right_comm p.1 (Pi.single p.2.val.1 1) y, add_right_comm p.1 (Pi.single p.2.val.2 1) y]

private theorem shift_law (C : WilsonFamily g) (β : ℝ) (y : Site l) :
    MeasurePreserving (shift y) (wilsonLaw g l β C.haar) (wilsonLaw g l β C.haar) := by
  let : IsProbabilityMeasure C.haar := C.probability
  apply law_preserving
  · exact measurePreserving_piCongrLeft (α := fun _ : Edge l => g.image) (fun _ => C.haar) _
  · intro U
    change (∑ p, cost (shift y U) p) = ∑ p, cost U p
    simp_rw [shift_cost]
    exact ((Equiv.addRight y).prodCongr (Equiv.refl Directions)).sum_comp (cost U)

def V (l : ℕ+) := (Fintype.card (Site l) : ℝ)

theorem face_mean_le (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (p : Face l) :
    V l * (∫ U, cost U p ∂wilsonLaw g l β C.haar) ≤ ∫ U, wilsonEnergy U ∂wilsonLaw g l β C.haar := by
  let μ := wilsonLaw g l β C.haar
  let e (x : Site l) (d : Directions) := ∫ U, cost U (x,d) ∂μ
  have ht (x : Site l) : e x p.2 = e p.1 p.2 := by
    have h := (shift_law C β (x-p.1)).integral_comp' (fun U => cost U (p.1,p.2))
    simp only [shift_cost, add_sub_cancel] at h
    exact h
  change V l * e p.1 p.2 ≤ ∫ U, (∑ q, cost U q) ∂μ
  rw [integral_finsetSum _ (fun q _ => law_int C hβ (cost_cont q)), Fintype.sum_prod_type]
  calc
    _ = ∑ x : Site l, e x p.2 := by simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, V]
    _ ≤ _ := Finset.sum_le_sum (fun x _ => Finset.single_le_sum (f := e x)
      (fun d _ => integral_nonneg fun U => (unitary_trace_cost_bounds _).1) (Finset.mem_univ p.2))

private theorem small_links {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ X : Fin 4 → g.image, (∀ j, dist (X j) 1 < r) →
      penalty (X 0 * (X 1 * ((X 2)⁻¹ * (X 3)⁻¹))) ≤ a := by
  let f (X : Fin 4 → g.image) := penalty (X 0 * (X 1 * ((X 2)⁻¹ * (X 3)⁻¹)))
  have hf : Continuous f := penalty_cont.comp ((continuous_apply _).mul
    ((continuous_apply _).mul ((continuous_apply _).inv.mul (continuous_apply _).inv)))
  obtain ⟨r,hr,hh⟩ := (Metric.continuousAt_iff.mp (hf.continuousAt (x := (1:Fin 4 → g.image)))) a ha
  refine ⟨r,hr, fun X hX => ?_⟩
  have h := hh ((dist_pi_lt_iff hr).mpr hX)
  have hz : f 1 = 0 := by simp [f, penalty_one]
  rw [hz, Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h.le

private theorem small_box (C : WilsonFamily g) {a : ℝ} (ha : 0 < a) :
    ∃ q : ℝ, 0 < q ∧ ∀ l : ℕ+, ∃ B : Set (Configuration g l), MeasurableSet B ∧
      (prior C l).real B = q ^ (4 * Fintype.card (Site l)) ∧ ∀ U ∈ B, wilsonEnergy U ≤ 6*a*V l := by
  obtain ⟨r,hr,hs⟩ := small_links (g := g) ha
  let O := Metric.ball (1:g.image) r
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  have hopen : IsOpen O := Metric.isOpen_ball
  refine ⟨C.haar.real O, ENNReal.toReal_pos (hopen.measure_pos C.haar
    ⟨1, Metric.mem_ball_self hr⟩).ne' (measure_ne_top _ _), ?_⟩
  intro l
  let B : Set (Configuration g l) := univ.pi (fun _ => O)
  refine ⟨B, MeasurableSet.univ_pi fun _ => hopen.measurableSet, ?_, ?_⟩
  · unfold Measure.real
    change ((Measure.pi (fun _ : Edge l => C.haar)) (univ.pi (fun _ => O))).toReal = _
    rw [Measure.pi_pi]
    simp [Edge, Fintype.card_prod, Axis, mul_comm]
  · intro U hU
    have hb (e : Edge l) : dist (U e) 1 < r := hU e (mem_univ _)
    have hc (p : Face l) : cost U p ≤ a := by
      let x := p.1
      let i := p.2.1.1
      let j := p.2.1.2
      let X : Fin 4 → g.image := ![U (x,i), U (x+Pi.single i 1,j), U (x+Pi.single j 1,i), U (x,j)]
      exact hs X (fun k => by fin_cases k <;> exact hb _)
    calc
      _ ≤ ∑ _ : Face l, a := Finset.sum_le_sum fun p _ => hc p
      _ = _ := by
        have hD : Fintype.card Directions = 6 := by decide
        simp [Face, Fintype.card_prod, hD, V]
        ring

private theorem partition_lower (C : WilsonFamily g) {a q : ℝ} (hq : 0 < q) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (B : Set (Configuration g l)) (hB : MeasurableSet B)
    (hm : (prior C l).real B = q ^ (4 * Fintype.card (Site l)))
    (hs : ∀ U ∈ B, wilsonEnergy U ≤ 6*a*V l) :
    Real.exp ((4*Real.log q - 6*β*a) * V l) ≤ part C l β := by
  let ν := prior C l
  let : IsProbabilityMeasure C.haar := C.probability
  have hi : Integrable (raw β) ν := prior_int C (Real.continuous_exp.comp (continuous_const.mul energy_cont))
  have hpow : q ^ (4*Fintype.card (Site l)) = Real.exp (4*Real.log q*V l) := by
    rw [show 4 * Real.log q * V l = ((4*Fintype.card (Site l):ℕ):ℝ) * Real.log q by push_cast; unfold V; ring,
      Real.exp_nat_mul, Real.exp_log hq]
  calc
    _ = (∫ _ in B, Real.exp (-β*(6*a*V l)) ∂ν) := by
      rw [setIntegral_const, smul_eq_mul, hm, hpow, ← Real.exp_add]
      congr 1
      ring
    _ ≤ ∫ U in B, raw β U ∂ν := setIntegral_mono_on (integrable_const _) hi.integrableOn hB
      (fun U hU => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hs U hU) (neg_nonpos.mpr hβ)))
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun U => (Real.exp_pos _).le) hi

private theorem energy_entropy (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) :
    β * (∫ U, wilsonEnergy U ∂wilsonLaw g l β C.haar) ≤ -Real.log (part C l β) := by
  let μ := wilsonLaw g l β C.haar
  let Z := part C l β
  have hz : 0 < Z := part_pos C l β
  let : IsProbabilityMeasure C.haar := C.probability
  let : IsProbabilityMeasure μ := law_probability C hβ
  have hi : Integrable (fun U : Configuration g l => β * wilsonEnergy U) μ :=
    law_int C hβ (continuous_const.mul energy_cont)
  have hj : Integrable (fun U : Configuration g l => Real.exp (β*wilsonEnergy U+Real.log Z)) μ :=
    law_int C hβ (Real.continuous_exp.comp ((continuous_const.mul energy_cont).add continuous_const))
  have he : (∫ U, Real.exp (β*wilsonEnergy U + Real.log Z) ∂μ) = 1 := by
    rw [gibbs_integral C β]
    have hp (U : Configuration g l) : raw β U * Real.exp (β*wilsonEnergy U + Real.log Z) = Z := by
      unfold raw
      rw [← Real.exp_add, show -β * wilsonEnergy U + (β*wilsonEnergy U+Real.log Z) = Real.log Z by ring,
        Real.exp_log hz]
    simp_rw [hp]
    simp [Z, (part_pos C l β).ne']
  have hh := integral_mono ((hi.add (integrable_const (Real.log Z))).add (integrable_const 1)) hj
    (fun U => Real.add_one_le_exp (β*wilsonEnergy U+Real.log Z))
  change (∫ U, (β*wilsonEnergy U + Real.log Z)+1 ∂μ) ≤ _ at hh
  have hi' : Integrable (fun U => β*wilsonEnergy U + Real.log Z) μ := hi.add (integrable_const _)
  rw [integral_add hi' (integrable_const 1), integral_add hi (integrable_const (Real.log Z)),
    integral_const_mul, he] at hh
  have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
  simp only [integral_const, hμ, one_smul] at hh
  linarith

/-- Every fixed oriented plaquette becomes flat in mean, uniformly in the
period, including periods that diverge simultaneously with beta. -/
theorem uniform_face_mean (C : WilsonFamily g) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, ∀ (β : ℝ), b ≤ β → ∀ (l : ℕ+) (p : Face l),
      (∫ U, cost U p ∂wilsonLaw g l β C.haar) < ε := by
  obtain ⟨q,hq,hbox⟩ := small_box C (show 0 < ε/12 by positivity)
  refine ⟨max 1 ((8*|Real.log q|+1)/ε), ?_⟩
  intro β hb l p
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans hb)
  obtain ⟨B,hB,hm,hs⟩ := hbox l
  have hZ := Real.log_le_log (Real.exp_pos _) (partition_lower C hq l hβ.le B hB hm hs)
  rw [Real.log_exp] at hZ
  have hS := energy_entropy (l := l) C hβ.le
  have hV : 0 < V l := by unfold V; positivity
  have hp := mul_le_mul_of_nonneg_left (face_mean_le C hβ.le p) hβ.le
  have hb' := (div_le_iff₀ hε).mp ((le_max_right ..).trans hb)
  have ha := neg_abs_le (Real.log q)
  apply (mul_lt_mul_iff_right₀ (mul_pos hβ hV)).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr hb') hV.le,
    mul_nonneg (sub_nonneg.mpr ha) hV.le]

end
end YangMillsPlaquette
