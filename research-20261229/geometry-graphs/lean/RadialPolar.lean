import RadialBound
import ConeMeasure
import JointMoment

/-! From a scalar radial certificate to vector marginals. -/
noncomputable section
open MeasureTheory Set RadialTriangle
open OMA.S_finance_convex_body_complete_mixability
namespace ConeRows

def scaled {d : ℕ} (μ : Measure (E d)) (r : ℝ) := μ.map (fun x => r • x)

variable {μ ν : Measure (E 2)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma scaled_prob (μ : Measure (E 2)) [IsProbabilityMeasure μ] (r : ℝ) :
    IsProbabilityMeasure (scaled μ r) :=
  Measure.isProbabilityMeasure_map (by fun_prop : Measurable (fun x : E 2 => r • x)).aemeasurable

lemma scaled_integral (μ : Measure (E 2)) (r : ℝ) (f : Test 2) :
    (∫ x, f x ∂scaled μ r) = value μ f r := by
  exact integral_map (by fun_prop : Measurable (fun x : E 2 => r • x)).aemeasurable
    f.continuous.aestronglyMeasurable

omit [IsProbabilityMeasure ν] in
lemma minus_value (hs : scaled ν (-1) = ν) (f : Test 2) (r : ℝ) :
    value ν f (-r) = value ν f r := by
  conv_rhs => rw [← hs]
  unfold scaled value
  rw [integral_map (by fun_prop : Measurable (fun x : E 2 => (-1:ℝ) • x)).aemeasurable
    (show Continuous (fun x : E 2 => f (r • x)) by fun_prop).aestronglyMeasurable]
  simp

lemma value_add (f g : Test 2) (r : ℝ) :
    value ν (f+g) r = value ν f r + value ν g r := by
  let T : C(E 2,E 2) := ⟨fun x => r • x,by fun_prop⟩
  exact integral_add (μ := ν) ((f.compContinuous T).integrable _) ((g.compContinuous T).integrable _)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma radial_beta (hp : Polar μ ν) (f : Test 2) (r : ℝ) :
    avg (fun t => value ν f (t/5)) r r 0 = value μ f (r/5) := by
  let T : C(E 2,E 2) := ⟨fun x => (r/5) • x,by fun_prop⟩
  have hh (t : ℝ) : value ν (f.compContinuous T) t = value ν f (r*t/5) := by
    unfold value T
    simp [smul_smul,div_mul_eq_mul_div]
  have h := hp (f.compContinuous T) 1 (by constructor <;> norm_num)
  simp only [one_pow,one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,hh,mul_assoc,
    intervalIntegral.integral_const_mul] at h
  rw [beta,← h]
  simp [value,T]

omit [IsProbabilityMeasure ν] in
lemma radial_pair (hp : Polar μ ν) (f g : Test 2) :
    2 * avg (fun t => value ν (f+g) (t/5)/2) 5 5 0 =
      (∫ x, f x ∂μ)+(∫ x, g x ∂μ) := by
  have hv : 2 * avg (fun t => value ν (f+g) (t/5)/2) 5 5 0 =
      avg (fun t => value ν (f+g) (t/5)) 5 5 0 := by
    unfold avg
    rw [← SquareFan.tri_mul]
    apply SquareFan.tri_congr
    intros
    ring
  rw [hv,radial_beta hp,value_add]
  norm_num [value]

#print axioms radial_beta
#print axioms radial_pair
end ConeRows
