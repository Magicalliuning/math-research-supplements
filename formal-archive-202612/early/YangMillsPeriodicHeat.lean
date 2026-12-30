import YangMillsHausdorff

/-! An interior-time reading on a periodic transfer circle has a forward and
a backward exponential for each nonnegative energy difference. Backward
propagation may retain nonzero mass near zero even at arbitrarily large
period. Replacing it by a constant at one positive reference time costs only
O(1/L) for every subsequent fixed reading. -/
namespace YangMillsPeriodicHeat
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def heat (σ : FiniteMeasure ℝ) (s : ℝ) :=
  ∫ E, Real.exp (-s * max E 0) ∂(σ : Measure ℝ)

def reading (σ : FiniteMeasure ℝ) (b L s : ℝ) := b + heat σ s + heat σ (L-s)

theorem heat_nonneg (σ : FiniteMeasure ℝ) (s : ℝ) : 0 ≤ heat σ s :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private theorem heat_int (σ : FiniteMeasure ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun E : ℝ => Real.exp (-s * max E 0)) (σ : Measure ℝ) := by
  apply (integrable_const (μ := (σ : Measure ℝ)) (1:ℝ)).mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))).aestronglyMeasurable
  apply Eventually.of_forall
  intro E
  change ‖Real.exp (-s * max E 0)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (le_max_right _ _))

/-- The error bound is uniform over energy and needs no lower cutoff. -/
theorem backward_scalar {L t u E : ℝ} (hu : 0 ≤ u) (hL : 0 < L-2*t-u) (hE : 0 ≤ E) :
    0 ≤ Real.exp (-(L-t-u)*E) - Real.exp (-(L-t)*E) ∧
      Real.exp (-(L-t-u)*E) - Real.exp (-(L-t)*E) ≤
        (u/(L-2*t-u)) * Real.exp (-t*E) := by
  let d := L-2*t-u
  have hd : 0 < d := hL
  have ref : Real.exp (-(L-t)*E) = Real.exp (-(L-t-u)*E) * Real.exp (-u*E) := by
    rw [← Real.exp_add]; congr 1; ring
  have main : Real.exp (-(L-t-u)*E) = Real.exp (-t*E) * Real.exp (-(d*E)) := by
    rw [← Real.exp_add]; congr 1; dsimp [d]; ring
  have huE : 0 ≤ u*E := mul_nonneg hu hE
  have one : 1 - Real.exp (-u*E) ≤ u*E := by linarith [Real.add_one_le_exp (-u*E)]
  have damp : d * E * Real.exp (-(d*E)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (d*E)]
  have bd : Real.exp (-(d*E)) * (u*E) ≤ u / d := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [mul_le_mul_of_nonneg_left damp hu]
  rw [ref,← mul_one_sub]
  constructor
  · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by linarith : -u*E ≤ 0)))
  · calc
      _ ≤ Real.exp (-(L-t-u)*E) * (u*E) := mul_le_mul_of_nonneg_left one (Real.exp_pos _).le
      _ = Real.exp (-t*E) * (Real.exp (-(d*E)) * (u*E)) := by rw [main,mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left bd (Real.exp_pos _).le).trans_eq (mul_comm ..)

theorem backward_bound (σ : FiniteMeasure ℝ) {L t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hL : 0 < L-2*t-u) :
    0 ≤ heat σ (L-(t+u)) - heat σ (L-t) ∧
      heat σ (L-(t+u)) - heat σ (L-t) ≤ (u/(L-2*t-u)) * heat σ t := by
  let f (s E : ℝ) := Real.exp (-s * max E 0)
  have ha := heat_int σ (s:=L-(t+u)) (by linarith)
  have hb := heat_int σ (s:=L-t) (by linarith)
  have he (E : ℝ) : 0 ≤ f (L-(t+u)) E - f (L-t) E ∧
      f (L-(t+u)) E - f (L-t) E ≤ (u/(L-2*t-u))*f t E := by
    simpa only [f,sub_add_eq_sub_sub] using backward_scalar hu hL (le_max_right E 0)
  unfold heat
  rw [← integral_sub ha hb, ← integral_const_mul]
  exact ⟨integral_nonneg fun E => (he E).1,
    integral_mono (ha.sub hb) ((heat_int σ ht).const_mul _) fun E => (he E).2⟩

/-- Fixing the backward contribution at reference time t preserves all fixed
later-time limits as the physical circumference tends to infinity. Only a
bound at t is used; the positive spectrum can accumulate at zero. -/
theorem freeze_backward {ι : Type*} {G : Filter ι} (σ : ι → FiniteMeasure ℝ)
    (b L : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hL : Tendsto L G atTop)
    {t : ℝ} (ht : 0 ≤ t) {B : ℝ} (bounded : ∀ᶠ i in G, reading (σ i) (b i) (L i) t ≤ B)
    {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun i => reading (σ i) (b i) (L i) (t+u) -
      (heat (σ i) (t+u) + (b i + heat (σ i) (L i-t)))) G (𝓝 0) := by
  have hl : Tendsto (fun i => L i - 2*t - u) G atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hL.eventually_ge_atTop (k+2*t+u)] with i hi using (by linarith)
  have hq : Tendsto (fun i => u/(L i-2*t-u)*B) G (𝓝 0) := by
    simpa using! ((tendsto_const_nhds (x:=u)).div_atTop hl).mul_const B
  apply squeeze_zero' _ _ hq
  · filter_upwards [hl.eventually_gt_atTop 0] with i hi
    have h := (backward_bound (σ i) ht hu hi).1
    unfold reading
    linarith
  · filter_upwards [hl.eventually_gt_atTop 0,bounded] with i hi hB
    have h := (backward_bound (σ i) ht hu hi).2
    have base : heat (σ i) t ≤ B := by
      unfold reading at hB
      linarith [hb i,heat_nonneg (σ i) (L i - t)]
    have hbnd := h.trans (mul_le_mul_of_nonneg_left base (div_nonneg hu hi.le))
    unfold reading
    linarith

end
end YangMillsPeriodicHeat
