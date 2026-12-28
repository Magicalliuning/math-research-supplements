import YangMillsCycleTransport
import YangMillsWilsonTransfer
import Mathlib.Algebra.QuadraticDiscriminant

/-! Exact one-coordinate Haar-floor contraction for the Wilson kinetic increment
on the entire centered real L² space, stated on measurable L² representatives. -/

namespace YangMillsKineticHaar

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonTransfer YangMillsResponse MeasureTheory Filter Set
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup}

private instance imageSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Weighted Cauchy-Schwarz with no division by the mass of the weight. -/
private theorem weighted_square {X : Type*} [MeasurableSpace X] (μ : Measure X) (r f : X → ℝ)
    (hr : ∀ x, 0 ≤ r x) (ir : Integrable r μ)
    (i₁ : Integrable (fun x => r x * f x) μ) (i₂ : Integrable (fun x => r x * f x ^ 2) μ) :
    (∫ x, r x * f x ∂μ)^2 ≤ (∫ x, r x ∂μ) * ∫ x, r x * f x^2 ∂μ := by
  have hv (t : ℝ) : 0 ≤ (∫ x, r x ∂μ) * (t*t) +
      (-2 * ∫ x, r x * f x ∂μ) * t + ∫ x, r x * f x^2 ∂μ := by
    calc
      0 ≤ ∫ x, r x * (t - f x)^2 ∂μ := integral_nonneg (fun x => mul_nonneg (hr x) (sq_nonneg _))
      _ = ∫ x, (r x * (t*t) + (r x * f x) * (-2*t)) + r x * f x^2 ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by ring
      _ = _ := by
        have ht : Integrable (fun x => r x * (t*t)) μ := ir.mul_const _
        have hb : Integrable (fun x => (r x * f x) * (-2*t)) μ := i₁.mul_const _
        have htb : Integrable (fun x => r x * (t*t) + (r x * f x) * (-2*t)) μ := ht.add hb
        rw [integral_add htb i₂, integral_add ht hb, integral_mul_const, integral_mul_const]
        ring
  have h := discrim_le_zero hv
  unfold discrim at h
  nlinarith

/-- A continuous probability density with a uniform Haar component contracts
every centered real L² representative, including at residual mass zero. -/
theorem haar_floor_l2 (C : WilsonFamily g) (k : g.image → ℝ) (hk : Continuous k)
    {a b : ℝ} (ha : 0 ≤ a) (floor : ∀ x, a ≤ k x) (upper : ∀ x, k x ≤ b)
    (unit : (∫ x, k x ∂C.haar) = 1) (f : g.image → ℝ)
    (hf : MemLp f 2 C.haar) (hcent : (∫ x, f x ∂C.haar) = 0) :
    let K := fun u => ∫ x, k x * f (x*u) ∂C.haar
    MemLp K 2 C.haar ∧ (∫ u, (K u)^2 ∂C.haar) ≤ (1-a)^2 * ∫ u, (f u)^2 ∂C.haar := by
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := YangMillsCycle.right_invariant C
  let r := fun x => k x - a
  have cr : Continuous r := hk.sub continuous_const
  have nr (x) : 0 ≤ r x := sub_nonneg.mpr (floor x)
  have br (x) : ‖r x‖ ≤ b := by
    rw [Real.norm_eq_abs, abs_of_nonneg (nr x)]
    exact (sub_le_self _ ha).trans (upper x)
  have ir := compact_int C.haar cr
  have mass : (∫ x, r x ∂C.haar) = 1-a := by
    dsimp only [r]
    rw [integral_sub (compact_int C.haar hk) (integrable_const _), unit]
    simp
  have fi : Integrable f C.haar := hf.integrable (by norm_num)
  have fi₂ := hf.integrable_sq
  have slice {F : g.image → ℝ} (hF : Integrable F C.haar) (u : g.image) :
      Integrable (fun x => r x * F (x*u)) C.haar := by
    have ht := (measurePreserving_mul_right C.haar u).integrable_comp_of_integrable hF
    exact ht.bdd_mul cr.aestronglyMeasurable (ae_of_all _ br)
  have joint {F : g.image → ℝ} (hF : Integrable F C.haar) :
      Integrable (fun p : g.image × g.image => r p.1 * F (p.1*p.2)) (C.haar.prod C.haar) := by
    have base : Integrable (fun p : g.image × g.image => F p.2) (C.haar.prod C.haar) :=
      hF.comp_snd _
    have ht := (measurePreserving_prod_mul C.haar C.haar).integrable_comp_of_integrable base
    exact ht.bdd_mul (cr.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => br p.1)
  let K := fun u => ∫ x, r x * f (x*u) ∂C.haar
  let S := fun u => ∫ x, r x * (f (x*u))^2 ∂C.haar
  have same (u) : (∫ x, k x * f (x*u) ∂C.haar) = K u := by
    have hi : Integrable (fun x => f (x*u)) C.haar :=
      (measurePreserving_mul_right C.haar u).integrable_comp_of_integrable fi
    have hsi : Integrable (fun x => a * f (x*u)) C.haar := hi.const_mul a
    calc
      _ = ∫ x, r x*f (x*u) + a*f (x*u) ∂C.haar := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by dsimp only [r]; ring
      _ = _ := by
        rw [integral_add (slice fi u) hsi, integral_const_mul, integral_mul_right_eq_self,
          hcent, mul_zero, add_zero]
  have hs (u) : (K u)^2 ≤ (1-a) * S u := by
    simpa only [K, S, mass] using
      weighted_square C.haar r (fun x => f (x*u)) nr ir (slice fi u) (slice fi₂ u)
  have js := joint fi₂
  have iS : Integrable S C.haar := js.integral_prod_right
  have iK : Integrable K C.haar := (joint fi).integral_prod_right
  have ik₂ : Integrable (fun u => (K u)^2) C.haar := by
    apply (iS.const_mul (1-a)).mono' (iK.aestronglyMeasurable.pow 2)
    exact ae_of_all _ fun u => by
      change ‖(K u)^2‖ ≤ (1-a) * S u
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (K u))]
      exact hs u
  have eqS : (∫ u, S u ∂C.haar) = (1-a) * ∫ u, (f u)^2 ∂C.haar := by
    unfold S
    rw [← integral_integral_swap (f := fun x u => r x * (f (x*u))^2) js]
    simp_rw [integral_const_mul, integral_mul_left_eq_self (μ := C.haar) (fun u => (f u)^2)]
    rw [integral_mul_const,mass]
  change MemLp (fun u => ∫ x, k x * f (x*u) ∂C.haar) 2 C.haar ∧ _
  simp_rw [same]
  refine ⟨(memLp_two_iff_integrable_sq iK.aestronglyMeasurable).mpr ik₂, ?_⟩
  have h := integral_mono ik₂ (iS.const_mul (1-a)) hs
  rw [integral_const_mul,eqS] at h
  nlinarith only [h]

/-- Convolution preserves the Haar mean up to the mass of the density. -/
theorem convolution_mean (C : WilsonFamily g) (k : g.image → ℝ) (hk : Continuous k)
    {b : ℝ} (hb : ∀ x, ‖k x‖ ≤ b) (f : g.image → ℝ) (hf : Integrable f C.haar) :
    (∫ u, ∫ x, k x * f (x*u) ∂C.haar ∂C.haar) =
      (∫ x, k x ∂C.haar) * ∫ u, f u ∂C.haar := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  have base : Integrable (fun p : g.image × g.image => f p.2) (C.haar.prod C.haar) :=
    hf.comp_snd _
  have jt : Integrable (fun p : g.image × g.image => k p.1 * f (p.1 * p.2))
      (C.haar.prod C.haar) :=
    ((measurePreserving_prod_mul C.haar C.haar).integrable_comp_of_integrable base).bdd_mul
      (hk.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hb p.1)
  rw [← integral_integral_swap (f := fun x u => k x * f (x*u)) jt]
  simp_rw [integral_const_mul, integral_mul_left_eq_self (μ := C.haar) f]
  rw [integral_mul_const]

def linkMass (C : WilsonFamily g) (β : ℝ) : ℝ := ∫ x, incrementWeight β x ∂C.haar

def linkDensity (C : WilsonFamily g) (β : ℝ) (x : g.image) : ℝ :=
  incrementWeight β x / linkMass C β

private theorem increment_continuous (β : ℝ) : Continuous (incrementWeight (g := g) β) := by
  have he : Continuous (fun x : g.image => x.val.val.trace.re) := by
    apply Complex.continuous_re.comp
    exact continuous_finsetSum _ (fun i _ =>
      (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i i)
  unfold incrementWeight
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub ((he.comp continuous_inv).div_const _)))

theorem link_mass_bounds (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-2*β) ≤ linkMass C β ∧ linkMass C β ≤ 1 := by
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have ik := compact_int C.haar (increment_continuous (g := g) β)
  have hb (x : g.image) : Real.exp (-2*β) ≤ incrementWeight β x ∧ incrementWeight β x ≤ 1 := by
    have hh := YangMillsWilsonLink.unitary_trace_cost_bounds x⁻¹
    exact ⟨Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ (sub_nonneg.mpr hh.2)]),
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hh.1)⟩
  constructor
  · simpa [linkMass] using integral_mono (integrable_const (μ := C.haar) (Real.exp (-2*β))) ik (fun x => (hb x).1)
  · simpa [linkMass] using integral_mono ik (integrable_const (μ := C.haar) (1:ℝ)) (fun x => (hb x).2)

/-- Exact Wilson kernel (including inverse-link convention). No connectedness
assumption is made on the gauge group, and f ranges over all real L² tests. -/
theorem wilson_centered_l2 (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (f : g.image → ℝ)
    (hf : MemLp f 2 C.haar) (hz : (∫ x, f x ∂C.haar) = 0) :
    let q := 1 - Real.exp (-2*β) / linkMass C β
    let K := fun u => ∫ x, linkDensity C β x * f (x*u) ∂C.haar
    0 ≤ q ∧ q < 1 ∧ MemLp K 2 C.haar ∧
      (∫ u, (K u)^2 ∂C.haar) ≤ q^2 * ∫ u, (f u)^2 ∂C.haar := by
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have hmass := link_mass_bounds C hβ
  have zm : 0 < linkMass C β := (Real.exp_pos _).trans_le hmass.1
  have floor (x : g.image) : Real.exp (-2*β) / linkMass C β ≤ linkDensity C β x := by
    apply div_le_div_of_nonneg_right _ zm.le
    have hh := (YangMillsWilsonLink.unitary_trace_cost_bounds x⁻¹).2
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hh)]
  have upper (x : g.image) : linkDensity C β x ≤ 1 / linkMass C β := by
    apply div_le_div_of_nonneg_right _ zm.le
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
      (YangMillsWilsonLink.unitary_trace_cost_bounds x⁻¹).1)
  have hu : (∫ x, linkDensity C β x ∂C.haar) = 1 := by
    simp only [linkDensity, integral_div]
    exact div_self zm.ne'
  exact ⟨sub_nonneg.mpr ((div_le_one zm).mpr hmass.1), by linarith [div_pos (Real.exp_pos (-2*β)) zm],
    haar_floor_l2 C _ ((increment_continuous β).div_const _) (div_nonneg (Real.exp_pos _).le zm.le)
      floor upper hu f hf hz⟩

/-- All iterates preserve the centered real L² space and have the geometric norm bound. -/
theorem wilson_iterate_l2 (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (f : g.image → ℝ)
    (hf : MemLp f 2 C.haar) (hz : (∫ x, f x ∂C.haar) = 0) (n : ℕ) :
    let q := 1 - Real.exp (-2*β) / linkMass C β
    let K := fun (v : g.image → ℝ) u => ∫ x, linkDensity C β x * v (x*u) ∂C.haar
    let v := (K^[n]) f
    MemLp v 2 C.haar ∧ (∫ u, v u ∂C.haar) = 0 ∧
      (∫ u, (v u)^2 ∂C.haar) ≤ (q^2)^n * ∫ u, (f u)^2 ∂C.haar := by
  let : IsProbabilityMeasure C.haar := C.probability
  let q := 1 - Real.exp (-2*β) / linkMass C β
  let K := fun (v : g.image → ℝ) u => ∫ x, linkDensity C β x * v (x*u) ∂C.haar
  have zm : 0 < linkMass C β := (Real.exp_pos _).trans_le (link_mass_bounds C hβ).1
  have hk (x : g.image) : ‖linkDensity C β x‖ ≤ 1 / linkMass C β := by
    have pos : 0 ≤ linkDensity C β x := div_nonneg (Real.exp_pos _).le zm.le
    rw [Real.norm_eq_abs, abs_of_nonneg pos]
    apply div_le_div_of_nonneg_right _ zm.le
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
      (YangMillsWilsonLink.unitary_trace_cost_bounds x⁻¹).1)
  have cent (v : g.image → ℝ) (hv : MemLp v 2 C.haar) (hzero : (∫ u, v u ∂C.haar) = 0) :
      (∫ u, K v u ∂C.haar) = 0 := by
    unfold K
    rw [convolution_mean C (linkDensity C β) ((increment_continuous β).div_const _) hk v
      (hv.integrable (by norm_num)), hzero, mul_zero]
  change MemLp ((K^[n]) f) 2 C.haar ∧ (∫ u, ((K^[n]) f) u ∂C.haar) = 0 ∧
    (∫ u, (((K^[n]) f) u)^2 ∂C.haar) ≤ (q^2)^n * ∫ u, (f u)^2 ∂C.haar
  induction n with
  | zero => exact ⟨hf, hz, by simp⟩
  | succ n ih =>
    obtain ⟨hi, hc, hnorm⟩ := ih
    have hstep := wilson_centered_l2 C hβ _ hi hc
    simp only [Function.iterate_succ_apply']
    refine ⟨hstep.2.2.1, cent _ hi hc, ?_⟩
    calc
      _ ≤ q^2 * ∫ u, (((K^[n]) f) u)^2 ∂C.haar := hstep.2.2.2
      _ ≤ q^2 * ((q^2)^n * ∫ u, (f u)^2 ∂C.haar) :=
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
      _ = _ := by rw [pow_succ]; ring

end
end YangMillsKineticHaar

