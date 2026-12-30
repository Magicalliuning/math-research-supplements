import CentralInterval
import Mathlib.Tactic.LinearCombination

/-! A uniform row and two interchangeable partners. The integral formula
works on every reflected segment, including coincident endpoints. -/
noncomputable section
open MeasureTheory Set
namespace CentralInterval

def Partners (R : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc (-R) R,
    x+y+z = 0 → 0 ≤ f x + g y + g z

variable {R : ℝ} {f g : ℝ → ℝ}

def evenSum (f : ℝ → ℝ) (x : ℝ) := f x + f (-x)
def segment (f : ℝ → ℝ) (a b : ℝ) :=
  ∫ u in (0:ℝ)..1, evenSum f (a + (b-a)*u)

private lemma primitive (hf : Continuous f) (s : ℝ) :
    (∫ x in 0..s, evenSum f x) = mass f s := by
  have hn : Continuous (fun x => f (-x)) := by fun_prop
  unfold evenSum mass
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hn.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,neg_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

lemma mass_neg (f : ℝ → ℝ) (s : ℝ) : mass f (-s) = -mass f s := by
  unfold mass
  rw [neg_neg,intervalIntegral.integral_symm]

lemma segment_eval (hf : Continuous f) (a b : ℝ) :
    (b-a)*segment f a b = mass f b - mass f a := by
  by_cases h : b-a = 0
  · rw [show b = a by linarith]; ring
  have he : Continuous (evenSum f) := by unfold evenSum; fun_prop
  have hw := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun x => evenSum f (a+x)) h
  rw [intervalIntegral.integral_comp_add_left,smul_eq_mul,
    mul_zero,mul_one,add_zero,show a+(b-a)=b by ring] at hw
  unfold segment
  rw [hw,← mul_assoc,mul_inv_cancel₀ h,one_mul,← primitive hf,← primitive hf]
  linarith only [intervalIntegral.integral_add_adjacent_intervals
    (he.intervalIntegrable (μ := volume) 0 a) (he.intervalIntegrable a b)]

lemma segment_nonneg (hf : Continuous f) (hg : Continuous g) (h : Partners R f g)
    (a b c d e j : ℝ) (ha : a ∈ Icc (-R) R) (hb : b ∈ Icc (-R) R)
    (hc : c ∈ Icc (-R) R) (hd : d ∈ Icc (-R) R)
    (he : e ∈ Icc (-R) R) (hj : j ∈ Icc (-R) R)
    (hs : a+c+e = 0) (ht : b+d+j = 0) :
    0 ≤ segment f a b + segment g c d + segment g e j := by
  have hi (F : ℝ → ℝ) (hF : Continuous F) (s t : ℝ) :
      IntervalIntegrable (fun u => evenSum F (s+(t-s)*u)) volume (0:ℝ) 1 := by
    exact (show Continuous (fun u => evenSum F (s+(t-s)*u)) by unfold evenSum; fun_prop).intervalIntegrable _ _
  unfold segment
  rw [← intervalIntegral.integral_add (hi f hf a b) (hi g hg c d),
      ← intervalIntegral.integral_add ((hi f hf a b).add (hi g hg c d)) (hi g hg e j)]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u hu
  have blendIn {x y : ℝ} (p : x ∈ Icc (-R) R) (q : y ∈ Icc (-R) R) :
      x+(y-x)*u ∈ Icc (-R) R := by
    obtain ⟨px,qx⟩ := p
    obtain ⟨py,qy⟩ := q
    obtain ⟨pu,qu⟩ := hu
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right px (sub_nonneg.mpr qu),
        mul_le_mul_of_nonneg_right py pu]
    · nlinarith only [mul_le_mul_of_nonneg_right qx (sub_nonneg.mpr qu),
        mul_le_mul_of_nonneg_right qy pu]
  have negIn {x : ℝ} (p : x ∈ Icc (-R) R) : -x ∈ Icc (-R) R :=
    ⟨by linarith [p.2], by linarith [p.1]⟩
  have h₁ := blendIn ha hb
  have h₂ := blendIn hc hd
  have h₃ := blendIn he hj
  have heq : a+(b-a)*u + (c+(d-c)*u) + (e+(j-e)*u) = 0 := by
    linear_combination (1-u)*hs + u*ht
  unfold evenSum
  linarith only [h _ h₁ _ h₂ _ h₃ heq,
    h _ (negIn h₁) _ (negIn h₂) _ (negIn h₃) (by linarith only [heq])]

#print axioms segment_eval
#print axioms segment_nonneg
end CentralInterval
