import ChargeBudget

/-! A complete-mixability consequence for the actual convex mixture law.
The geometric inputs are three specified couplings and two dominations. -/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace ConeRows

variable {C K : Set (E 2)} {μ ν σ B H : Law} {f : Test 2} {b h : ℝ}

structure Satellites (C K : Set (E 2)) (μ σ B H : Law) (b h : ℝ) : Prop where
  first : Triple K σ B B
  second : Triple K (scaled B (-1/2)) H H
  buffer : Triple C H H H
  bpos : 0 ≤ b
  hpos : 0 ≤ h
  ble : B ≤ ENNReal.ofReal b • μ
  hle : H ≤ ENNReal.ofReal h • μ

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure B] [IsProbabilityMeasure H]

lemma Rim.combined (hr : Rim C K μ ν) (hc : Satellites C K μ σ B H b h)
    (hf : NonnegOnTriples K f) :
    0 ≤ (∫ x, f x ∂σ) + (34*b+136*h)*(∫ x, f x ∂μ) := by
  have h₁ := hc.first.test_one hf
  have h₂ := hr.charge hf hc.bpos hc.ble
  have h₃ := hc.second.test_one hf
  rw [scaled_integral] at h₃
  have h₄ := hr.remove hf hc.hpos hc.hle hc.buffer
  linarith only [h₁,h₂,h₃,h₄]

def mixture (μ σ : Law) (q t : ℝ) : Law :=
  ENNReal.ofReal q • μ + ENNReal.ofReal t • σ

variable [IsProbabilityMeasure σ] {q t : ℝ}

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure B] [IsProbabilityMeasure H] in
lemma mixture_prob (μ σ : Law) [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hs : q+t=1) :
    IsProbabilityMeasure (mixture μ σ q t) := by
  rw [isProbabilityMeasure_iff,mixture,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add hq ht,hs,ENNReal.ofReal_one]

lemma Rim.nonneg (hr : Rim C K μ ν) (hc : Satellites C K μ σ B H b h)
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hcost : t*(34*b+136*h) ≤ q)
    (hf : NonnegOnTriples K f) : 0 ≤ ∫ x, f x ∂mixture μ σ q t := by
  rw [mixture,integral_add_measure ((f.integrable μ).smul_measure ENNReal.ofReal_ne_top)
    ((f.integrable σ).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal ht,smul_eq_mul,smul_eq_mul]
  linarith only [mul_nonneg ht (hr.combined hc hf),
    mul_le_mul_of_nonneg_right hcost (hr.budget hf).1]

theorem Rim.mix (hr : Rim C K μ ν) (hc : Satellites C K μ σ B H b h)
    (hK : IsCompact K) (hz : 0 ∈ K)
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hs : q+t=1) (hcost : t*(34*b+136*h) ≤ q) :
    CompletelyMixable 3 (mixture μ σ q t) := by
  let ρ := mixture μ σ q t
  have hp : IsProbabilityMeasure ρ := mixture_prob μ σ hq ht hs
  apply mix_of_scalar (by decide : 0 < 3) hK ρ 0
  intro f
  let S := fun x : Fin 3 → E 2 => ∑ i, f (x i)
  have hcont : Continuous S := by unfold S; fun_prop
  have hn : (fixedSum 3 K 0).Nonempty := ⟨0,fun _ => hz,by simp⟩
  obtain ⟨x,hx,hmin⟩ := (fixedSum_compact hK 0).exists_isMinOn hn hcont.continuousOn
  refine ⟨x,hx,?_⟩
  let g := f - BoundedContinuousFunction.const (E 2) (S x/3)
  have hg : NonnegOnTriples K g := by
    intro y hy
    have hu : S x ≤ S y := hmin hy
    change 0 ≤ ∑ i, (f (y i) - S x / 3)
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    change 0 ≤ S y - 3 * (S x / 3)
    linarith
  have hv := hr.nonneg hc hq ht hcost hg
  change 0 ≤ ∫ y, f y - S x / 3 ∂ρ at hv
  rw [integral_sub (f.integrable _) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hv
  rw [Nat.cast_ofNat]
  change S x ≤ _
  linarith

#print axioms Rim.combined
#print axioms Rim.mix
end ConeRows
