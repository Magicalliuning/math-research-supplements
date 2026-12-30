import CriticalLift

/-! A root-of-unity criterion for exact complete mixability of quadratic
observables. Rotation-invariance of the source and the identified pushforward
law are separate from the algebraic averaging statement. -/
noncomputable section
open MeasureTheory Finset
open scoped Classical
open OMA.S_finance_convex_body_complete_mixability
namespace QuadraticLens
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem character_average (a w : ι → ℂ) (hw : ∀ i, w i ^ n = 1) :
    (∑ t : Fin n, ∑ i, a i * w i ^ t.val) =
      (n : ℂ) * ∑ i with w i = 1, a i := by
  rw [sum_comm,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun k => w i ^ k)]
  by_cases h : w i = 1
  · simp [h,mul_comm]
  rw [geom_sum_eq h,hw]
  simp [h]

def observable (w a : ι → ℂ) (b : ι → ι → ℂ) (t : ℕ) : ℂ :=
  (∑ i, a i * w i ^ t) + ∑ i, ∑ j, b i j * w i ^ t * w j ^ t

def invariantPart (w a : ι → ℂ) (b : ι → ι → ℂ) : ℂ :=
  (∑ i with w i = 1, a i) + ∑ i, ∑ j with w i * w j = 1, b i j

theorem quadratic_average (w a : ι → ℂ) (b : ι → ι → ℂ) (hw : ∀ i, w i ^ n = 1) :
    (∑ t : Fin n, observable w a b t.val) = n * invariantPart w a b := by
  unfold observable invariantPart
  rw [sum_add_distrib,character_average a w hw,mul_add]
  congr 1
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  have hr (j : ι) : (w i * w j)^n = 1 := by rw [mul_pow,hw,hw,mul_one]
  simpa only [mul_pow,mul_assoc] using character_average (b i) (fun j => w i * w j) hr

variable {α : Type*} [MeasurableSpace α] {d : ℕ}

theorem orbit (μ : Measure α) [IsProbabilityMeasure μ]
    (T : Fin n → α → α) (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (F : α → E d) (hF : Measurable F) (s : E d)
    (h : ∀ᵐ x ∂μ, ∑ t, F (T t x) = s) :
    CompletelyMixable n (μ.map F) := by
  let Φ : α → Fin n → E d := fun x t => F (T t x)
  have hm : Measurable Φ := measurable_pi_lambda _ fun i => hF.comp (hT i).measurable
  refine ⟨μ.map Φ,Measure.isProbabilityMeasure_map hm.aemeasurable,?_,s,?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hm]
    change μ.map (F ∘ T i) = _
    rw [← Measure.map_map hF (hT i).measurable,(hT i).map_eq]
  · have he : MeasurableSet {Y : Fin n → E d | ∑ i, Y i = s} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    rw [ae_map_iff hm.aemeasurable he]
    exact h

/-- If the constant frequency in every coordinate is deterministic then
sampling a common input at the n phases gives a coupling of the given law.
Repeated frequencies are allowed and are tested by their full invariant block. -/
theorem orbit_mix (μ : Measure α) [IsProbabilityMeasure μ]
    (T : Fin n → α → α) (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (F : α → E d) (hF : Measurable F) (w : ι → ℂ) (hw : ∀ i, w i ^ n = 1)
    (c : E d) (h : ∀ᵐ x ∂μ, ∀ j : Fin d, ∃ (a : ι → ℂ) (b : ι → ι → ℂ),
      (∀ t, (F (T t x) j : ℂ) = observable w a b t.val) ∧
        invariantPart w a b = (c j : ℂ)) :
    CompletelyMixable n (μ.map F) := by
  apply orbit μ T hT F hF (n • c)
  filter_upwards [h] with x hx
  apply PiLp.ext
  intro j
  obtain ⟨a,b,hab,hc⟩ := hx j
  have hs : (∑ t, F (T t x)).ofLp j = ∑ t, F (T t x) j :=
    map_sum (EuclideanSpace.proj j) _ _
  have hn : (n • c).ofLp j = (n:ℝ)*c j := by
    change EuclideanSpace.proj j (n • c) = _
    rw [map_nsmul,nsmul_eq_mul]
    rfl
  rw [hs,hn]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  simpa only [hab,hc] using
    (show (∑ t : Fin n, (F (T t x) j : ℂ)) = (n:ℂ) * invariantPart w a b by
      simp only [hab,quadratic_average w a b hw])

#print axioms quadratic_average
#print axioms orbit_mix
end QuadraticLens
