import Mathlib

namespace Cut04
open Finset
set_option maxHeartbeats 600000

/-- Fourier mass on the two entries exchanged across the peak set. -/
theorem peak_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) (i j : ι) (hij : i ≠ j) (g : ℝ)
    (hi : g^2 ≤ e i) (hj : g^2 ≤ e j) :
    2*g^2 ≤ ∑ t, e t := by
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset ι))
    (f := e) (fun k _ _ => he k)
  rw [sum_pair hij] at h
  linarith

/-- Lower bounds for the Fourier peak gap and the uniform background. -/
theorem peak_constants (L q : ℝ) (hq : 25 ≤ q) (hl : 0 < L) (hs : L^2 = q+1) :
    17/5 ≤ (L-1)*(1-4/q) ∧ 2/3 ≤ 1-2*(L-1)/q := by
  have hp : 0 < q := by linarith
  have ht : 509/100 ≤ L := by nlinarith
  have h1 : 21/25 ≤ 1-4/q := by
    have h : 4/q ≤ 4/25 := by rw [div_le_iff₀ hp]; linarith
    linarith
  have h2 : 2*(L-1)/q ≤ 1/3 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg (show 0 ≤ L-5 by linarith) (show 0 ≤ L-1 by linarith)]
  constructor
  · linarith [mul_le_mul (show 409/100 ≤ L-1 by linarith) h1 (by norm_num)
      (show 0 ≤ L-1 by linarith)]
  · linarith

theorem punctured (D E g q : ℝ) (hq : 25 ≤ q) (hg : 17/5 ≤ g)
    (h : 2*g^2 ≤ D ∨ (2/3)^2*(2*q^2) ≤ D) (he : D ≤ E+4*4) :
    7 < E := by
  rcases h with h|h <;> nlinarith

theorem near_error (T B : ℝ) (ht : 0 ≤ T)
    (h1 : (19/10)^2*T^2 ≤ 26^2*25/4000000)
    (h2 : B^2 ≤ (4*26/25)*T^2) :
    T < 7/200 ∧ B < 7/100 := by
  constructor <;> nlinarith

theorem near_peak (L B a b : ℝ) (hl : 0 < L) (hs : L^2 = 26)
    (hb : B ≤ 7/100) (ha : 193/200 ≤ a) (hf : b ≤ 213/200) :
    3 ≤ (L*a-2*(L-1)/25-B) - (b+2*(L-1)/25+B) ∧
    1/2 ≤ 187/200-2*(L-1)/25-B := by
  have h : 509/100 ≤ L := by nlinarith
  have h' : L ≤ 51/10 := by nlinarith
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha hl.le]

theorem near_punctured (D E : ℝ)
    (h : 2*3^2 ≤ D ∨ (1/2)^2*(2*25^2) ≤ D)
    (he : D ≤ E+4*4) : 2 ≤ E := by
  rcases h with h|h <;> linarith

#print axioms peak_pair
#print axioms peak_constants
#print axioms punctured
#print axioms near_error
#print axioms near_peak
#print axioms near_punctured
end Cut04
