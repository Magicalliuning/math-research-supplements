import Mathlib.Tactic

namespace Erdos564Profile
open Finset

/-- The cost of allowing every output pair for a fixed monochromatic root. -/
theorem root_margin (C L d : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    let q := 100 * (C + L + d^2 + 20)
    1 + (L + 4 + C - q)/3 - 1/2 + d^2/2 ≤ -q/8 := by
  dsimp
  nlinarith [sq_nonneg d]

/-- Budget per k^2 when at most A positions of the sample are absent. -/
theorem profile_margin (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    let A := 100 * (C + L + 20)
    (C + L + 4)/3 - (A-2)/2 ≤ -A/3 ∧
    (C - A + L + 4)/3 - 1/2 ≤ -A/4 := by
  dsimp
  constructor <;> linarith

/-- A collision estimate on retained members rules out mass in large cells.
    i indexes the joint outcome (test, observed pattern). m is the fraction
    of the cell in the entire population, u its retained mass. -/
theorem heavy_budget {ι : Type*} (s : Finset ι) (p m u : ι → ℝ)
    (g : ℕ) (hg : 0 < g) (η a : ℝ) (hη : 0 < η) (ha : 0 < a)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∀ i ∈ s, η ≤ m i)
    (hu : ∀ i ∈ s, 0 ≤ u i)
    (hmass : ∑ i ∈ s, p i * m i ≤ 1)
    (hcoll : ∑ i ∈ s, p i * u i ^ g ≤ a ^ g) :
    η * (∑ i ∈ s, p i * u i) ≤ a + η * a := by
  have one (i : ι) (hi : i ∈ s) :
      a^(g-1) * (η * (p i * u i)) ≤
        a^g * (p i * m i) + η * (p i * u i ^ g) := by
    have hpi := hp i hi
    have hmi := hη.le.trans (hm i hi)
    have hui := hu i hi
    have hpow (z : ℝ) : z^g = z^(g-1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel hg]
    by_cases h : u i ≤ a
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [hpow a]
      have h' := mul_le_mul (hm i hi) h hui hmi
      nlinarith only [mul_le_mul_of_nonneg_left h'
        (show 0 ≤ a^(g-1) * p i by positivity)]
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [hpow (u i)]
      have h' := pow_le_pow_left₀ ha.le (le_of_not_ge h) (g-1)
      nlinarith only [mul_le_mul_of_nonneg_right h'
        (show 0 ≤ η * p i * u i by positivity)]
  have hs := sum_le_sum one
  simp only [sum_add_distrib, ← mul_sum] at hs
  have h := hs.trans (add_le_add (mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ a^g by positivity)) (mul_le_mul_of_nonneg_left hcoll hη.le))
  apply le_of_mul_le_mul_left _ (show 0 < a^(g-1) by positivity)
  rw [show a^g = a^(g-1) * a by rw [← pow_succ, Nat.sub_add_cancel hg]] at h
  linarith only [h]

/-- Charging every failure until the label is discarded. Large retention
    and few failures force many useful steps on the same history. -/
theorem useful_steps {ι : Type*} (s : Finset ι) (keep loss : ι → ℝ)
    (w ρ : ℝ) (hw : 0 < w) (hr : 0 < ρ)
    (hkeep : ∀ i ∈ s, keep i ≤ 1)
    (hloss : ∀ i ∈ s, 0 ≤ loss i)
    (hk : w * s.card ≤ ∑ i ∈ s, keep i)
    (hl : ∑ i ∈ s, loss i ≤ w * ρ * s.card / 4) :
    w * s.card / 2 ≤ ((s.filter fun i => w/4 ≤ keep i ∧ loss i ≤ ρ).card : ℝ) := by
  classical
  let good (i : ι) := w/4 ≤ keep i ∧ loss i ≤ ρ
  have one (i : ι) (hi : i ∈ s) :
      ρ * keep i ≤ ρ * w/4 + loss i + (if good i then ρ else 0) := by
    have h := hkeep i hi
    have h' := hloss i hi
    split_ifs with hg
    · nlinarith
    · unfold good at hg
      by_cases hb : w/4 ≤ keep i
      · have hh := not_le.mp (fun hle => hg ⟨hb,hle⟩)
        nlinarith
      · nlinarith
  have hh := sum_le_sum one
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← sum_filter, sum_const, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hr
  change _ ≤ ρ * ((s.filter good).card : ℝ)
  linarith only [mul_le_mul_of_nonneg_left hk hr.le, hl, hh]

#print axioms root_margin
#print axioms profile_margin
#print axioms heavy_budget
#print axioms useful_steps
end Erdos564Profile
