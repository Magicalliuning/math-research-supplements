import Mathlib

noncomputable section
open Real

namespace WilsonAngle

private theorem from_nonneg (θ x : ℝ) (ht : 0 ≤ sin θ)
    (hx : 0 ≤ x) (hp : x ≤ π/2) :
    ∃ d : ℝ, |d| ≤ x ∧ sin x ≤ |sin (θ+d)| := by
  let r := arcsin (sin θ)
  have h0 : 0 ≤ r := arcsin_nonneg.mpr ht
  have hu : r ≤ π/2 := arcsin_le_pi_div_two _
  have he : sin r = sin θ := sin_arcsin (neg_one_le_sin _) (sin_le_one _)
  let b := min x (π/2-r)
  have hb : 0 ≤ b := le_min hx (sub_nonneg.mpr hu)
  have hbx : b ≤ x := min_le_left _ _
  have hbr : b ≤ π/2-r := min_le_right _ _
  have hx' : x ≤ r+b := by
    dsimp [b]
    rcases le_total x (π/2-r) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hs : sin x ≤ sin (r+b) := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith) hx'
  have hc : cos θ = cos r ∨ cos θ = -cos r := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq r]
  rcases hc with hh | hh
  · refine ⟨b, by rwa [abs_of_nonneg hb], ?_⟩
    apply le_trans _ (le_abs_self _)
    rw [sin_add, hh, ← he, ← sin_add]
    exact hs
  · refine ⟨-b, by rwa [abs_neg, abs_of_nonneg hb], ?_⟩
    apply le_trans _ (le_abs_self _)
    rw [sin_add, hh, ← he, cos_neg, sin_neg, neg_mul_neg, ← sin_add]
    exact hs

/-- An unknown incoming momentum phase does not worsen the sine threshold. -/
theorem reach (θ x : ℝ) (hx : 0 ≤ x) (hp : x ≤ π/2) :
    ∃ d : ℝ, |d| ≤ x ∧ sin x ≤ |sin (θ+d)| := by
  rcases le_total 0 (sin θ) with h | h
  · exact from_nonneg θ x h hx hp
  obtain ⟨d, hd, ht⟩ := from_nonneg (-θ) x (by rw [sin_neg]; linarith) hx hp
  refine ⟨-d, by rwa [abs_neg], ?_⟩
  rw [show θ + -d = -(-θ+d) by ring, sin_neg, abs_neg]
  exact ht

/-- Removing a soft angular penalty from a rate gives a mass bound. -/
theorem cost_gap {J penalty m q : ℝ}
    (hq : 0 ≤ q) (h : q + penalty < J)
    (hh : J ≤ Real.sqrt (m^2+q^2) + penalty) (hm : 0 ≤ m) :
    0 < Real.sqrt ((J-penalty)^2 - q^2) ∧
      Real.sqrt ((J-penalty)^2 - q^2) ≤ m := by
  have hp : q < J-penalty := by linarith
  have hs : J-penalty ≤ Real.sqrt (m^2+q^2) := by linarith
  constructor
  · apply Real.sqrt_pos.2
    nlinarith
  · apply (Real.sqrt_le_iff).2
    refine ⟨hm, ?_⟩
    have hu := pow_le_pow_left₀ (hq.trans hp.le) hs 2
    rw [Real.sq_sqrt (by positivity)] at hu
    linarith
end WilsonAngle

#print axioms WilsonAngle.reach
#print axioms WilsonAngle.cost_gap
