import YangMillsLinkAffinity
import Mathlib.LinearAlgebra.Vandermonde

namespace YangMillsDensityShift
open MeasureTheory YangMillsCut YangMillsResponse YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsLinkDensity YangMillsPlaquette YangMillsLinkAffinity
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private theorem point_tv (p q m : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    8*m*|p-q| ≤ (2*m^2+16)*(p+q)-32*Real.sqrt (p*q) := by
  let u := Real.sqrt p
  let v := Real.sqrt q
  have a : u^2=p := Real.sq_sqrt hp
  have b : v^2=q := Real.sq_sqrt hq
  have diff : |p-q|=|u-v| *(u+v) := by
    calc
      _ = |(u-v)*(u+v)| := by congr 1; rw [← a,← b]; ring
      _ = _ := by rw [abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [diff,Real.sqrt_mul hp]
  change _ ≤ (2*m^2+16)*(p+q)-32*(u*v)
  calc
    _ ≤ (2*m^2+16)*(u^2+v^2)-32*(u*v) := by
      nlinarith only [sq_nonneg (m*(u+v)-4*|u-v|),sq_abs (u-v),sq_nonneg (m*(u-v))]
    _ = _ := by rw [a,b]

theorem integral_tv {X : Type*} [MeasurableSpace X] (μ : Measure X) (p q : X → ℝ)
    (np : ∀ x, 0 ≤ p x) (nq : ∀ x, 0 ≤ q x) (ip : Integrable p μ) (iq : Integrable q μ)
    (ia : Integrable (fun x => Real.sqrt (p x*q x)) μ)
    (up : (∫ x, p x ∂μ)=1) (uq : (∫ x, q x ∂μ)=1) :
    (∫ x, |p x-q x| ∂μ)^2 ≤ 8*(1-∫ x, Real.sqrt (p x*q x) ∂μ) := by
  let m := ∫ x, |p x-q x| ∂μ
  have idiff : Integrable (fun x => |p x-q x|) μ := (ip.sub iq).abs
  have is : Integrable (fun x => (2*m^2+16)*(p x+q x)) μ := (ip.add iq).const_mul _
  have it : Integrable (fun x => 32*Real.sqrt (p x*q x)) μ := ia.const_mul _
  have bound := integral_mono (idiff.const_mul (8*m)) (is.sub it) (fun x => point_tv _ _ m (np x) (nq x))
  change (∫ x, 8*m*|p x-q x| ∂μ) ≤ ∫ x, (2*m^2+16)*(p x+q x)-32*Real.sqrt (p x*q x) ∂μ at bound
  rw [integral_const_mul,integral_sub is it,integral_const_mul,integral_const_mul,integral_add ip iq,up,uq] at bound
  change 8*m*m ≤ _ at bound
  change m^2 ≤ _
  linarith

/-- Quantitative translation continuity of the actual Wilson one-link density
with an arbitrary fixed exterior, independent of the volume. -/
theorem wilson_shift (hl : 1 < l.val) (C : WilsonFamily g) (U : Configuration g l)
    (e : Edge l) {β : ℝ} (hb : 0 ≤ β) (h : g.image) :
    (∫ u, |conditional C U e β (u*h)-conditional C U e β (u*h⁻¹)| ∂C.haar)^2 ≤
      48*β*penalty h := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsMulRightInvariant := right_invariant C
  let p := conditional C U e β
  have cp := conditional_cont C U e β
  have one (z : g.image) : (∫ u, p (u*z) ∂C.haar)=1 := by
    have hm := measurePreserving_mul_right C.haar z
    have eqn : (∫ u, p (u*z) ∂C.haar) = ∫ u, p u ∂C.haar := by
      conv_rhs => rw [← hm.map_eq,integral_map hm.measurable.aemeasurable cp.aestronglyMeasurable]
    exact eqn.trans (conditional_one ..)
  have k := integral_tv C.haar (fun u => p (u*h)) (fun u => p (u*h⁻¹))
    (fun u => (conditional_pos ..).le) (fun u => (conditional_pos ..).le)
    (compact_int _ (cp.comp (continuous_mul_const h))) (compact_int _ (cp.comp (continuous_mul_const h⁻¹)))
    (compact_int _ (Real.continuous_sqrt.comp ((cp.comp (continuous_mul_const h)).mul
      (cp.comp (continuous_mul_const h⁻¹))))) (one h) (one h⁻¹)
  have a := integrated_affinity hl C U e hb h
  change _ ≤ ∫ u, Real.sqrt (p (u*h)*p (u*h⁻¹)) ∂C.haar at a
  change (∫ u, |p (u*h)-p (u*h⁻¹)| ∂C.haar)^2 ≤ _
  linarith [Real.add_one_le_exp (-6*β*penalty h)]

/-- If every derivative of orders 1 to n vanishes along an exponential
polynomial with n distinct frequencies, all its nonconstant terms vanish. -/
theorem finite_type {n : ℕ} (v a : Fin n → ℂ) (distinct : Function.Injective v)
    (flat : ∀ j : Fin n, (∑ i, a i*v i^(j.val+1))=0) :
    ∀ i, v i ≠ 0 → a i=0 := by
  have h : (fun i => a i*v i)=0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct (by
    intro j
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using flat j)
  intro i hi
  exact (mul_eq_zero.mp (congrFun h i)).resolve_right hi

end
end YangMillsDensityShift
