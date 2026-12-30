import Mathlib
/- The finite real part of the great-circle theorem. No Weyl representation
   or trigonometric integration is postulated by these lemmas. -/
namespace Joint04
open Finset
set_option maxHeartbeats 500000

theorem mode (s z t : ℝ) (hz : 0 ≤ z) (ht : t ≤ s) :
    min ((s-1)^2) (s^2/2) ≤ (s+z-1)^2 + 2*z*(s-t) + t^2/2 := by
  by_cases h : s ≤ 2*z
  · apply (min_le_right _ _).trans
    nlinarith [sq_nonneg (s+z-1), mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ 4*z-s-t by linarith)]
  · push Not at h
    by_cases k : 0 ≤ 4*s-2-z
    · apply (min_le_left _ _).trans
      nlinarith [mul_nonneg hz k, sq_nonneg (t-2*z)]
    · push Not at k
      apply (min_le_right _ _).trans
      nlinarith [sq_nonneg (t-2*z), sq_nonneg (3*s/2-1),
        mul_nonneg (show 0 ≤ s/2-z by linarith)
          (show 0 ≤ 2-4*s+s/2+z by linarith)]

noncomputable def pick (s : ℝ) : ℕ := if (s-1)^2 ≤ s^2/2 then 1 else 0

theorem affine_minorant (s a : ℝ) :
    2*a*(s-pick s) - a^2*(2-pick s) ≤ min ((s-1)^2) (s^2/2) := by
  unfold pick
  split_ifs with h
  · rw [min_eq_left h]
    push_cast
    nlinarith [sq_nonneg (s-1-a)]
  · rw [min_eq_right (le_of_not_ge h)]
    push_cast
    nlinarith [sq_nonneg (s-2*a)]

theorem rounded_sum (s e : Fin 312 → ℝ)
    (hs : ∑ i, s i = 325/2)
    (he : ∀ i, min ((s i-1)^2) ((s i)^2/2) ≤ e i) :
    1/1848 ≤ ∑ i, e i := by
  let n : ℕ := ∑ i, pick (s i)
  have hn : ∑ i, (pick (s i) : ℝ) = (n : ℝ) := by unfold n; push_cast; rfl
  have bound (a : ℝ) : 2*a*(325/2-n) - a^2*(624-n) ≤ ∑ i, e i := by
    have h := sum_le_sum (s := univ)
        (fun i _ => (affine_minorant (s i) a).trans (he i))
    simp only [sum_sub_distrib, ← mul_sum, hs, hn, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith
  by_cases h : n ≤ 162
  · have hr : (n:ℝ) ≤ 162 := by exact_mod_cast h
    linarith [bound (1/924)]
  · have ht : 163 ≤ n := by omega
    have hr : 163 ≤ (n:ℝ) := by exact_mod_cast ht
    linarith [bound (-1/924)]

theorem mean_25 (s z t e : Fin 312 → ℝ)
    (hs : ∑ i, s i = 325/2)
    (hz : ∀ i, 0 ≤ z i) (ht : ∀ i, t i ≤ s i)
    (he : ∀ i, (s i+z i-1)^2+2*z i*(s i-t i)+(t i)^2/2 ≤ e i) :
    1/13 + 1/15615600 ≤ 1/13 + (2/(25*26^2))*(∑ i, e i) := by
  have h := rounded_sum s e hs (fun i => (mode _ _ _ (hz i) (ht i)).trans (he i))
  linarith

#print axioms mode
#print axioms affine_minorant
#print axioms rounded_sum
#print axioms mean_25
end Joint04

namespace Joint04
open Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 500000
noncomputable section

def excess (a b d : ℂ) : ℝ :=
  (‖b‖^2+‖d‖^2+‖a‖^2-1)^2 + 2*‖conj a*b + a*conj d‖^2 + 2*‖b*d‖^2

theorem complex_mode (a b d : ℂ) :
    (‖b‖^2+‖d‖^2+‖a‖^2-1)^2 + 2*‖a‖^2*(‖b‖^2+‖d‖^2-2*‖b‖*‖d‖)
      + (2*‖b‖*‖d‖)^2/2 ≤ excess a b d := by
  have r := abs_norm_sub_norm_le (conj a*b) (-(a*conj d))
  rw [norm_neg, sub_neg_eq_add, norm_mul, norm_mul, norm_conj, norm_conj] at r
  have rr := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs] at rr
  unfold excess
  rw [norm_mul b d]
  linarith

theorem complex_mean (a b d : Fin 312 → ℂ)
    (hs : ∑ i, (‖b i‖^2 + ‖d i‖^2) = 325/2) :
    1/13 + 1/15615600 ≤
      1/13 + (2/(25*26^2))*(∑ i, excess (a i) (b i) (d i)) := by
  exact mean_25 (fun i => ‖b i‖^2+‖d i‖^2) (fun i => ‖a i‖^2)
    (fun i => 2*‖b i‖*‖d i‖) _ hs (fun _ => sq_nonneg _)
    (fun i => by nlinarith [sq_nonneg (‖b i‖ - ‖d i‖)])
    (fun i => complex_mode (a i) (b i) (d i))

#print axioms complex_mode
#print axioms complex_mean
end
end Joint04
