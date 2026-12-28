import FormalConjecturesForMathlib.Combinatorics.LimitObjects.Tournamenton
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! Weighted square contraction of the normalized integral operator of a tournamenton. -/

open MeasureTheory LimitObjects

namespace TournamentonKernelContraction

def kernel (W : Tournamenton) (x y : UnitInterval) : ℝ := 2 * (W (x,y) : ℝ)

noncomputable def step (W : Tournamenton) (f : UnitInterval → ℝ) (x : UnitInterval) : ℝ :=
  ∫ y, kernel W x y * f y

noncomputable def incoming (W : Tournamenton) (x : UnitInterval) : ℝ :=
  ∫ y, kernel W y x

private theorem kernel_nonneg (W : Tournamenton) (x y : UnitInterval) : 0 ≤ kernel W x y :=
  mul_nonneg (by norm_num) (W (x,y)).property.1

private theorem kernel_bound (W : Tournamenton) (x y : UnitInterval) : ‖kernel W x y‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg W x y)]
  unfold kernel
  linarith [(W (x,y)).property.2]

private theorem kernel_measurable (W : Tournamenton) :
    Measurable (fun z : UnitInterval × UnitInterval => kernel W z.1 z.2) :=
  measurable_const.mul (measurable_subtype_coe.comp W.measurable)

private theorem square_of_weighted_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k f : α → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk : Integrable k μ)
    (h1 : Integrable (fun x => k x * f x) μ) (h2 : Integrable (fun x => k x * f x^2) μ) :
    (∫ x, k x * f x ∂μ)^2 ≤ (∫ x, k x ∂μ) * ∫ x, k x * f x^2 ∂μ := by
  have quad (t : ℝ) :
      0 ≤ (∫ x, k x ∂μ) * (t*t) + (-2 * ∫ x, k x * f x ∂μ) * t +
        ∫ x, k x * f x^2 ∂μ := by
    have hi : 0 ≤ ∫ x, (k x * (t*t) + (k x * f x) * (-2*t) + k x * f x^2) ∂μ := by
      apply integral_nonneg
      intro x
      change 0 ≤ k x * (t*t) + (k x * f x) * (-2*t) + k x * f x^2
      calc
        0 ≤ k x * (t-f x)^2 := mul_nonneg (hk0 x) (sq_nonneg _)
        _ = _ := by ring
    have ht : Integrable (fun x => k x * (t*t)) μ := hk.mul_const _
    have hb : Integrable (fun x => k x * f x * (-2*t)) μ := h1.mul_const _
    have htb : Integrable (fun x => k x * (t*t) + k x * f x * (-2*t)) μ := ht.add hb
    rw [integral_add htb h2, integral_add ht hb, integral_mul_const, integral_mul_const] at hi
    nlinarith only [hi]
  have hd := discrim_le_zero quad
  unfold discrim at hd
  nlinarith

/-- Applies to every square-integrable test function for which the first and
second moments are integrable. The weight is the incoming degree of `2W`. -/
theorem weighted_contraction (W : Tournamenton) (f : UnitInterval → ℝ)
    (hf : Integrable f) (hf2 : Integrable (fun y => f y^2)) :
    (∫ x, incoming W x * (step W f x)^2) ≤ ∫ y, incoming W y * f y^2 := by
  let μ : Measure UnitInterval := volume
  let g (z : UnitInterval × UnitInterval) := kernel W z.1 z.2 * f z.2^2
  have hprod : Integrable g (μ.prod μ) := by
    have base : Integrable (fun z : UnitInterval × UnitInterval => f z.2^2) (μ.prod μ) := by
      simpa [μ] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod hf2
    exact base.bdd_mul (c := 2) (kernel_measurable W).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => kernel_bound W z.1 z.2)
  calc
    _ ≤ ∫ x : UnitInterval, ∫ y : UnitInterval, g (x,y) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x =>
          mul_nonneg (integral_nonneg fun y => kernel_nonneg W y x) (sq_nonneg _)
      · exact hprod.integral_prod_left
      · refine Filter.Eventually.of_forall fun x => ?_
        have hm := (kernel_measurable W).comp
          (measurable_const.prodMk measurable_id : Measurable (fun y : UnitInterval => (x,y)))
        have hmt := (kernel_measurable W).comp
          (measurable_id.prodMk measurable_const : Measurable (fun y : UnitInterval => (y,x)))
        have hk : Integrable (kernel W x) := Integrable.of_bound hm.aestronglyMeasurable 2
          (Filter.Eventually.of_forall fun y => kernel_bound W x y)
        have ht : Integrable (fun y => kernel W y x) := Integrable.of_bound hmt.aestronglyMeasurable 2
          (Filter.Eventually.of_forall fun y => kernel_bound W y x)
        have hsum : (∫ y, kernel W x y) + incoming W x = 2 := by
          unfold incoming
          rw [← integral_add hk ht]
          calc
            _ = ∫ _ : UnitInterval, (2 : ℝ) := by
              apply integral_congr_ae
              refine Filter.Eventually.of_forall fun y => ?_
              dsimp [kernel]
              linarith [W.tournament x y]
            _ = _ := by simp
        have hj := square_of_weighted_integral (kernel_nonneg W x) hk
          (hf.bdd_mul (c := 2) hm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => kernel_bound W x y))
          (hf2.bdd_mul (c := 2) hm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => kernel_bound W x y))
        have hcoeff : incoming W x * (∫ y, kernel W x y) ≤ 1 := by
          nlinarith [sq_nonneg (incoming W x - 1), congrArg (fun t => incoming W x * t) hsum]
        have hpos : 0 ≤ ∫ y, g (x,y) := integral_nonneg fun y =>
          mul_nonneg (kernel_nonneg W x y) (sq_nonneg _)
        calc
          _ ≤ incoming W x * ((∫ y, kernel W x y) * ∫ y, g (x,y)) :=
            mul_le_mul_of_nonneg_left hj (integral_nonneg fun y => kernel_nonneg W y x)
          _ ≤ ∫ y, g (x,y) := by
            rw [← mul_assoc]
            exact (mul_le_mul_of_nonneg_right hcoeff hpos).trans_eq (one_mul _)
    _ = ∫ y : UnitInterval, ∫ x : UnitInterval, g (x,y) := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      exact integral_mul_const (f y^2) _

/-- The incoming normalized tournament operator. -/
noncomputable def backward (W : Tournamenton) (f : UnitInterval → ℝ) (x : UnitInterval) : ℝ :=
  ∫ y, kernel W y x * f y

/-- Complementary outgoing and incoming messages give a square bound for every
nonnegative test density `h` of unit mass. Taking `h = step W 1` gives the
ordinary square contraction for a two-edge central arm, on inputs `h*g`. -/
theorem complementary_test (W : Tournamenton) (h g : UnitInterval → ℝ)
    (hpos : ∀ x, 0 ≤ h x) (hh : Integrable h) (hmass : ∫ y, h y = 1)
    (hg : Integrable (fun y => h y * g y)) (hg2 : Integrable (fun y => h y * g y^2)) :
    (∫ x, step W h x * (backward W (fun y => h y*g y) x)^2) ≤
      ∫ y, (step W (fun _ => 1) y) * (h y*g y^2) := by
  let μ : Measure UnitInterval := volume
  let a (z : UnitInterval × UnitInterval) := kernel W z.2 z.1 * (h z.2*g z.2^2)
  have hprod : Integrable a (μ.prod μ) := by
    have hb : Integrable (fun z : UnitInterval × UnitInterval => h z.2*g z.2^2) (μ.prod μ) := by
      simpa [μ] using (integrable_const (μ := μ) (1 : ℝ)).mul_prod hg2
    exact hb.bdd_mul (c := 2) ((kernel_measurable W).comp measurable_swap).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => kernel_bound W z.2 z.1)
  calc
    _ ≤ ∫ x : UnitInterval, ∫ y : UnitInterval, a (x,y) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x =>
          mul_nonneg (integral_nonneg fun y => mul_nonneg (kernel_nonneg W x y) (hpos y)) (sq_nonneg _)
      · exact hprod.integral_prod_left
      · refine Filter.Eventually.of_forall fun x => ?_
        have ms := (kernel_measurable W).comp
          (measurable_const.prodMk measurable_id : Measurable (fun y : UnitInterval => (x,y)))
        have mt := (kernel_measurable W).comp
          (measurable_id.prodMk measurable_const : Measurable (fun y : UnitInterval => (y,x)))
        have hi : Integrable (fun y => kernel W y x * h y) := hh.bdd_mul (c := 2) mt.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => kernel_bound W y x)
        have ho : Integrable (fun y => kernel W x y * h y) := hh.bdd_mul (c := 2) ms.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => kernel_bound W x y)
        have hsum : step W h x + backward W h x = 2 := by
          unfold step backward
          rw [← integral_add ho hi]
          calc
            _ = ∫ y, (2 : ℝ) * h y := by
              apply integral_congr_ae
              refine Filter.Eventually.of_forall fun y => ?_
              dsimp [kernel]
              linear_combination (2 * h y) * (W.tournament x y)
            _ = 2 := by rw [integral_const_mul, hmass, mul_one]
        have h1 : Integrable (fun y => (kernel W y x * h y) * g y) := by
          simp only [mul_assoc]
          exact hg.bdd_mul (c := 2) mt.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => kernel_bound W y x)
        have h2 : Integrable (fun y => (kernel W y x * h y) * g y^2) := by
          simp only [mul_assoc]
          exact hg2.bdd_mul (c := 2) mt.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => kernel_bound W y x)
        have hj := square_of_weighted_integral (f := g)
          (fun y => mul_nonneg (kernel_nonneg W y x) (hpos y)) hi h1 h2
        have hj' : (backward W (fun y => h y*g y) x)^2 ≤
            backward W h x * ∫ y, a (x,y) := by simpa only [backward,a,mul_assoc] using hj
        have hcap : step W h x * backward W h x ≤ 1 := by
          nlinarith [sq_nonneg (step W h x-1), congrArg (fun z => step W h x * z) hsum]
        have ha : 0 ≤ ∫ y, a (x,y) := integral_nonneg fun y =>
          mul_nonneg (kernel_nonneg W y x) (mul_nonneg (hpos y) (sq_nonneg _))
        calc
          _ ≤ step W h x * (backward W h x * ∫ y, a (x,y)) :=
            mul_le_mul_of_nonneg_left hj' (integral_nonneg fun y =>
              mul_nonneg (kernel_nonneg W x y) (hpos y))
          _ ≤ ∫ y, a (x,y) := by
            rw [← mul_assoc]
            exact (mul_le_mul_of_nonneg_right hcap ha).trans_eq (one_mul _)
    _ = ∫ y : UnitInterval, ∫ x : UnitInterval, a (x,y) := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      simpa [a, step] using integral_mul_const (h y*g y^2) (fun x => kernel W y x)

end TournamentonKernelContraction
