import YangMillsExchangeBound
import YangMillsHaarProbe
import YangMillsCrossedHaar
import YangMillsPlaquette

namespace YangMillsPlaquette
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica MeasureTheory Set Filter
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem one_seam_bound (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (m : Mask l) (p : Face l)
    (hm : m (bottom p) ≠ m (topTime p)) (k : ℕ) :
    (∫ P, 1-bias β m P ∂law₂ C l β) ≤
      2 * ((k:ℝ) * (∫ U, cost U p ∂wilsonLaw g l β C.haar) + ∫ u, probe k u ∂C.haar) := by
  let μ := wilsonLaw g l β C.haar
  let : IsProbabilityMeasure μ := law_probability C hβ
  let F (U : Configuration g l) := probe k (plaquette U p.1 p.2.val.1 p.2.val.2)
  have hc : Continuous F := (probe_cont k).comp (plaq_cont ..)
  have hh := exchange_bound C hβ m (fun P => F P.1) (hc.comp continuous_fst) (fun P => probe_bounds k _)
  have hcros := crossed_haar_test C hβ m p hm (probe k) (probe_cont k)
    (fun u => by rw [abs_of_nonneg (probe_bounds k u).1]; exact (probe_bounds k u).2)
  change (∫ P, F (exchange m P).1 ∂law₂ C l β) = _ at hcros
  rw [hcros] at hh
  change _ ≤ 2 * ((1 - ∫ P, F P.1 ∂μ.prod μ) + _) at hh
  rw [integral_fun_fst] at hh
  simp only [probReal_univ, one_smul] at hh
  have hi := integral_mono (μ := μ) ((integrable_const 1).sub (law_int C hβ hc))
    ((law_int C hβ (cost_cont p)).const_mul (k:ℝ)) (fun U => probe_loss k (plaquette U p.1 p.2.val.1 p.2.val.2))
  change (∫ U, 1-F U ∂μ) ≤ ∫ U, (k:ℝ)*cost U p ∂μ at hi
  rw [integral_sub (integrable_const 1) (law_int C hβ hc), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hi
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by norm_num))

/-- Uniformity includes arbitrarily large periodic boxes and every mask with a genuine seam. -/
theorem uniform_swap_deficit (C : WilsonFamily g) (hg : g.IsSimple) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ β, B ≤ β → ∀ (l : ℕ+) (m : Mask l) (t : ZMod l.val), m t ≠ m (t+1) →
      (∫ P, 1-bias β m P ∂law₂ C l β) < ε := by
  obtain ⟨k,hk⟩ := ((haar_probe_zero C hg).eventually_lt_const (show 0 < ε/4 by positivity)).exists
  obtain ⟨B,hB⟩ := uniform_face_mean C (show 0 < ε/(4*((k:ℝ)+1)) by positivity)
  refine ⟨max 0 B, ?_⟩
  intro β hβ l m t ht
  let p : Face l := (YangMillsWilsonSlab.siteAt 0 t, ⟨(0,timeAxis), by decide⟩)
  have hm : m (bottom p) ≠ m (topTime p) := by
    change m (YangMillsWilsonSlab.siteAt 0 t (Fin.last 3)) ≠
      m ((YangMillsWilsonSlab.siteAt 0 t + Pi.single (Fin.last 3) 1 : Site l) (Fin.last 3))
    simpa only [YangMillsWilsonSlab.siteAt, Pi.add_apply, Pi.single_eq_same, Fin.snoc_last] using ht
  have hp := hB β ((le_max_right ..).trans hβ) l p
  have hmul := (lt_div_iff₀ (by positivity)).mp hp
  have hn : 0 ≤ ∫ U, cost U p ∂wilsonLaw g l β C.haar := integral_nonneg fun _ => (unitary_trace_cost_bounds _).1
  apply (one_seam_bound C ((le_max_left ..).trans hβ) m p hm k).trans_lt
  nlinarith

theorem running_swap_deficit (C : WilsonFamily g) (hg : g.IsSimple) (W : WilsonRegularity C)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ p (m : Mask (C.period p * C.denominator N))
      (t : ZMod (C.period p * C.denominator N).val), m t ≠ m (t+1) →
      (∫ P, 1-bias (C.beta N p) m P ∂law₂ C _ (C.beta N p)) < ε := by
  obtain ⟨B,hB⟩ := uniform_swap_deficit C hg hε
  filter_upwards [YangMillsInfrared.beta_eventually_exceeds W B] with N hN
  exact fun p => hB _ (hN p).le _

private theorem int_deficit (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (m : Mask l) :
    Integrable (fun P => 1-bias β m P) (law₂ C l β) := by
  let : IsProbabilityMeasure (wilsonLaw g l β C.haar) := law_probability C hβ
  apply (integrable_const 2).mono' (continuous_const.sub (bias_cont β m)).aestronglyMeasurable
  filter_upwards with P
  have h := abs_lt.mp (abs_bias_lt_one (g := g) β m P)
  change |1-bias β m P| ≤ 2
  rw [abs_le]
  constructor <;> linarith

/-- The L¹ estimate for a list allows the number of masks to vary when the sum of the
individual errors tends to zero. No spatial separation is required for this estimate. -/
theorem mean_factors_deficit (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (ms : List (Mask l)) :
    (∫ P, ‖1-factors β ms P‖ ∂law₂ C l β) ≤
      (ms.map fun m => ∫ P, 1-bias β m P ∂law₂ C l β).sum := by
  let μ := law₂ C l β
  let bound (ls : List (Mask l)) (P : Pair g l) := (ls.map fun m => 1-bias β m P).sum
  have hi (ls) : Integrable (bound ls) μ := by
    induction ls with
    | nil => exact integrable_zero _ _ _
    | cons m ls ih => exact (int_deficit C hβ m).add ih
  have he (ls) : (∫ P, bound ls P ∂μ) = (ls.map fun m => ∫ P, 1-bias β m P ∂μ).sum := by
    induction ls with
    | nil => simp [bound]
    | cons m ls ih =>
      change (∫ P, (1-bias β m P)+bound ls P ∂μ) = _ + _
      rw [integral_add (int_deficit C hβ m) (hi ls), ih]
      rfl
  have hc (ls : List (Mask l)) : Continuous (factors (g := g) β ls) := by
    induction ls with
    | nil => exact continuous_const
    | cons m ls ih => exact (Complex.continuous_ofReal.comp (bias_cont β m)).mul ih
  have hm : Integrable (fun P : Pair g l => ‖1-factors β ms P‖) μ :=
    (hi ms).mono' (continuous_const.sub (hc ms)).norm.aestronglyMeasurable (Eventually.of_forall (fun P => by
      simpa only [norm_norm] using factors_deficit β ms P))
  exact (integral_mono hm (hi ms) (factors_deficit β ms)).trans_eq (he ms)

end
end YangMillsPlaquette
