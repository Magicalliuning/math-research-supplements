import SignedReserve

/-! Cancellation by a second frame starting at the reflected partner.
No iteration of small homothetic copies is required. -/
noncomputable section
open Set MeasureTheory ConeRows
open OMA.S_finance_convex_body_complete_mixability
namespace SymmetricReserve

variable {d k : ℕ} {K : Set (E d)} {μ σ B H : Measure (E d)}
    {f : Test d} {a b h L : ℝ}

def expense (k b h : ℝ) := 2*k*b+k^2*h
def paid (k : ℝ) := 2*k+k^2

lemma cancel {k Y U V X X' W c : ℝ} (hk : 0 ≤ k)
    (hA : 0 ≤ Y+k*X) (hB : 0 ≤ X'+k*W)
    (h₁ : (X+X')/2-c ≤ b*V) (h₂ : W-c ≤ h*V)
    (hμ : V=U-c) (hv : 0 ≤ V)
    (ha : a ≤ 1) (hc : 0 ≤ (1-a)*V+c)
    (hL : paid k ≤ L) (hcost : expense k b h ≤ L*a) :
    0 ≤ Y+L*U := by
  have ep : 0 ≤ paid k := by unfold paid; positivity
  have w : 0 ≤ L-expense k b h-(L-paid k)*(1-a) := by
    linarith only [hcost,mul_nonneg ep (sub_nonneg.mpr ha)]
  rw [show U=V+c by linarith]
  unfold expense paid at *
  linarith only [hA,mul_nonneg hk hB,
    mul_le_mul_of_nonneg_left h₁ hk,mul_le_mul_of_nonneg_left h₂ (sq_nonneg k),
    mul_nonneg w hv,mul_nonneg (sub_nonneg.mpr hL) hc]

structure PairFrames (k : ℕ) (K : Set (E d)) (μ σ B H : Measure (E d)) (b h : ℝ) : Prop where
  first : Frame k K σ B
  second : Frame k K (reflect B) H
  evenH : reflect H = H
  bpos : 0 ≤ b
  hpos : 0 ≤ h
  ble : B ≤ ENNReal.ofReal b • μ
  hle : H ≤ ENNReal.ofReal h • μ

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure B] [IsProbabilityMeasure H]

theorem PairFrames.test (hh : PairFrames k K μ σ B H b h)
    (hK : IsCompact K) (hz : 0 ∈ K)
    (hs : ∀ᵐ x ∂μ, x ∈ K) (he : reflect μ = μ)
    (ha : a ≤ 1) (hm : Margin (k+1) K μ a)
    (hL : paid k ≤ L) (hcost : expense k b h ≤ L*a)
    (hf : SumTest (k+1) K f) : 0 ≤ eval σ f + L*eval μ f := by
  obtain ⟨v,hv,hg⟩ := pair_min hK hz f
  have hc := hm f hf v hv hg
  have h₁ := eval_dom hs hg hh.bpos hh.ble
  rw [eval_gap B] at h₁
  have h₂ := eval_dom hs hg hh.hpos hh.hle
  rw [gap_even hh.evenH] at h₂
  have hv' : 0 ≤ eval μ (gap f (pair f v)) :=
    integral_nonneg_of_ae (hs.mono fun x hx => hg x hx)
  exact cancel (by positivity : 0 ≤ (k:ℝ)) (hh.first.bound hf) (hh.second.bound hf)
    h₁ h₂ (gap_even he f _) hv' ha hc hL hcost

def mixLaw (μ σ : Measure (E d)) (q t : ℝ) :=
  ENNReal.ofReal q • μ + ENNReal.ofReal t • σ

theorem PairFrames.mix [IsProbabilityMeasure σ] (hh : PairFrames k K μ σ B H b h)
    (hK : IsCompact K) (hz : 0 ∈ K)
    (hs : ∀ᵐ x ∂μ, x ∈ K) (he : reflect μ = μ)
    (ha₀ : 0 ≤ a) (ha : a ≤ 1) (hm : Margin (k+1) K μ a)
    (hL : paid k ≤ L) (hcost : expense k b h ≤ L*a)
    {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hqt : q+t=1) (hfit : t*L ≤ q) :
    CompletelyMixable (k+1) (mixLaw μ σ q t) := by
  have hp : IsProbabilityMeasure (mixLaw μ σ q t) := by
    rw [isProbabilityMeasure_iff,mixLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      ← ENNReal.ofReal_add hq ht,hqt,ENNReal.ofReal_one]
  apply SumTest.mix (Nat.succ_pos _) hK hz
  intro f hf
  have ht' := hh.test hK hz hs he ha hm hL hcost hf
  have hp' := margin_test hK hz hs he ha₀ hm hf
  unfold eval mixLaw
  rw [integral_add_measure ((f.integrable μ).smul_measure ENNReal.ofReal_ne_top)
    ((f.integrable σ).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal ht,smul_eq_mul,smul_eq_mul]
  change 0 ≤ q*eval μ f + t*eval σ f
  linarith only [mul_nonneg ht ht',mul_le_mul_of_nonneg_right hfit hp']

#print axioms cancel
#print axioms PairFrames.test
#print axioms PairFrames.mix
end SymmetricReserve
