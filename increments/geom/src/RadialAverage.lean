import Height
import SectionVolume

/-! A radial averaging operator and its inverse on continuous tests.
No assumption that the centre lies in the interior is needed. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Radial

abbrev Test (X : Type) [TopologicalSpace X] := BoundedContinuousFunction X ℝ

variable {X Y Z : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [FirstCountableTopology Y] [TopologicalSpace Z]

lemma pull_int (μ : Measure X) [IsFiniteMeasure μ] (f : Test Z)
    {g : X → Z} (hg : Continuous g) : Integrable (fun x => f (g x)) μ :=
  Integrable.of_bound (f.continuous.comp hg).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

lemma pull_cont (μ : Measure X) [IsFiniteMeasure μ] (f : Test Z)
    {g : Y → X → Z} (hx : ∀ y, Continuous (g y)) (hy : ∀ x, Continuous fun y => g y x) :
    Continuous (fun y => ∫ x, f (g y x) ∂μ) :=
  continuous_of_dominated (fun y => (f.continuous.comp (hx y)).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (integrable_const ‖f‖) (Eventually.of_forall fun x => f.continuous.comp (hy x))

def avg (μ : Measure X) [IsProbabilityMeasure μ] (g : Y → X → Z)
    (hx : ∀ y, Continuous (g y)) (hy : ∀ x, Continuous fun y => g y x) (f : Test Z) :
    Test Y :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (pull_cont μ f hx hy) ‖f‖ fun y => by
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f (g y x))
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

def radius (d : ℕ) := (beta d).map (fun s => 1-s)

variable {d : ℕ}
lemma radius_prob (hd : 0 < d) : IsProbabilityMeasure (radius d) := by
  have := beta_prob hd
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma radius_mem (d : ℕ) : ∀ᵐ r ∂radius d, r ∈ Ioo (0:ℝ) 1 := by
  apply (ae_map_iff (by fun_prop : AEMeasurable (fun s : ℝ => 1-s) (beta d))
    measurableSet_Ioo).mpr
  filter_upwards [beta_ae d] with s hs
  exact ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩

lemma radius_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ r, f r ∂radius d) = ∫ r in (0:ℝ)..1, (d:ℝ)*r^(d-1)*f r := by
  rw [radius,integral_map (by fun_prop) hf.aestronglyMeasurable,beta_integral]
  simpa only [dens,sub_self,sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
      (fun r => (d:ℝ)*r^(d-1)*f r) 1

lemma radius_scale (hd : 0 < d) (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    s^d * (∫ r, f (s*r) ∂radius d) = ∫ r in (0:ℝ)..s, (d:ℝ)*r^(d-1)*f r := by
  rw [radius_integral _ (by fun_prop),← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.mul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (f := fun r => (d:ℝ)*r^(d-1)*f r) s
  rw [mul_zero,mul_one,← intervalIntegral.integral_const_mul] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  rw [mul_pow,show s^d = s^(d-1)*s by rw [← pow_succ,Nat.sub_add_cancel hd]]
  ring

lemma diff_limit (hd : 0 < d) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun s : ℝ =>
      ((∫ r, f r ∂radius d) - s^d * ∫ r, f (s*r) ∂radius d) / (1-s))
      (𝓝[<] 1) (𝓝 ((d:ℝ)*f 1)) := by
  let g := fun r : ℝ => (d:ℝ)*r^(d-1)*f r
  have hg : Continuous g := by unfold g; fun_prop
  have ht := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 1)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE _)
  rw [show g 1 = (d:ℝ)*f 1 by simp [g]] at ht
  apply ht.congr'
  filter_upwards with s
  rw [slope_def_field,radius_scale hd f hf,radius_integral f hf]
  exact (neg_div_neg_eq _ _).symm.trans (by rw [neg_sub,neg_sub])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def mean (hd : 0 < d) (f : Test E) : Test E :=
  letI := radius_prob hd
  avg (radius d) (fun x r => r • x) (by intros; fun_prop) (by intros; fun_prop) f

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma mean_apply (hd : 0 < d) (f : Test E) (x : E) :
    mean hd f x = ∫ r, f (r • x) ∂radius d := rfl

lemma swap (hd : 0 < d) (μ : Measure E) [IsFiniteMeasure μ] (f : Test E) (s : ℝ) :
    (∫ x, mean hd f (s • x) ∂μ) =
      ∫ r, ∫ x, f ((s*r) • x) ∂μ ∂radius d := by
  have := radius_prob hd
  simp only [mean_apply,smul_smul,mul_comm _ s]
  exact (integral_integral_swap (pull_int ((radius d).prod μ) f
    (show Continuous fun p : ℝ × E => (s*p.1) • p.2 by fun_prop))).symm

lemma edge_limit (hd : 0 < d) (μ : Measure E) [IsFiniteMeasure μ] (f : Test E) :
    Tendsto (fun s : ℝ =>
      ((∫ x, mean hd f x ∂μ) - s^d * ∫ x, mean hd f (s • x) ∂μ) / (1-s))
      (𝓝[<] 1) (𝓝 ((d:ℝ)*∫ x, f x ∂μ)) := by
  have h := diff_limit hd (fun t => ∫ x, f (t • x) ∂μ)
    (pull_cont μ f (g := fun t x => t • x) (by intros; fun_prop) (by intros; fun_prop))
  have h1 := swap hd μ f 1
  simp only [one_smul,one_mul] at h1 h
  simpa only [swap hd μ f,h1] using h

end Wang.Radial
