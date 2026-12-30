import Mathlib

/- A dimension-25 spectral estimate for a real list, and the final
   dimension cut for compressed Hermitian forms. No Weyl assumptions
   are encoded here. -/
open Finset
namespace Ququint
set_option maxHeartbeats 600000

noncomputable def tau : ℝ := 49/625
noncomputable def c : ℝ := 1/26

/-- Works even for signed lists y, though in the application yᵢ = λᵢ². -/
theorem list_max (y : Fin 25 → ℝ) (h : ∑ i, y i = 1)
    (h2 : ∑ i, (y i)^2 ≤ tau) (j : Fin 25) : y j ≤ 29/125 := by
  classical
  let s := (univ : Finset (Fin 25)).erase j
  have hc : s.card = 24 := by simp [s]
  have hu : ∑ i ∈ s, y i + y j = 1 := by
    simpa [s] using (sum_erase_add _ y (mem_univ j)).trans h
  have hv : ∑ i ∈ s, (y i)^2 + (y j)^2 ≤ tau := by
    simpa [s] using (sum_erase_add _ (fun i => (y i)^2) (mem_univ j)).trans_le h2
  have ha := sum_nonneg (s := s) (fun i _ => sq_nonneg (y i - 4/125))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul, hc, Nat.cast_ofNat] at ha
  unfold tau at hv
  nlinarith [sq_nonneg (y j - 29/125)]

theorem residual (y : Fin 25 → ℝ) (h : ∑ i, y i = 1)
    (h2 : ∑ i, (y i)^2 ≤ tau) :
    ∑ i, (y i)^3 - (∑ i, (y i)^2)^2 ≤ (37/125)*(∑ i, (y i)^2)
      - 2*(29/125)*(4/125) - (4/125)^2 + 25*(29/125)*(4/125)^2
      - (∑ i, (y i)^2)^2 := by
  have hb (i : Fin 25) : (y i)^3 ≤ (37/125)*(y i)^2 -
      (2*(29/125)*(4/125) + (4/125)^2)*y i + (29/125)*(4/125)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (list_max y h h2 i)) (sq_nonneg (y i - 4/125))]
  have hd := sum_le_sum (s := univ) (fun i _ => hb i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hd
  linarith

theorem residual_low (y : Fin 25 → ℝ) (h : ∑ i, y i = 1)
    (h2 : ∑ i, (y i)^2 ≤ tau) :
    ∑ i, (y i)^3 - (∑ i, (y i)^2)^2 ≤ (169/2000)^2 := by
  have hr := residual y h h2
  unfold tau at h2
  nlinarith [sq_nonneg ((∑ i, (y i)^2) - 49/625)]

theorem residual_flat (y : Fin 25 → ℝ) (h : ∑ i, y i = 1)
    (h2 : ∑ i, (y i)^2 = 1/13) :
    ∑ i, (y i)^3 - (∑ i, (y i)^2)^2 ≤ (833/10000)^2 := by
  have hr := residual y h (by rw [h2]; unfold tau; norm_num)
  rw [h2] at hr ⊢
  norm_num at hr ⊢
  linarith

/-- If every diagonal test gives a small value for one sign or the other,
the squared diagonal deviations cannot both stay within budget. -/
theorem cut {k : ℕ} (a b : Fin k → ℝ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : ∑ i, (a i - c)^2 ≤ x^2) (hb : ∑ i, (b i)^2 ≤ y^2)
    (hk : (x+y)^2 < k * (c-1/1000)^2) :
    ∃ i, 1/1000 < a i - |b i| := by
  by_contra! ht
  have bd (i : Fin k) :
      x*y * (c-1/1000)^2 ≤ (x+y)*(y*(a i-c)^2 + x*(b i)^2) := by
    have hh : c-1/1000 ≤ c-a i + |b i| := by linarith [ht i]
    have hp : 0 ≤ c-1/1000 := by unfold c; norm_num
    have hw : x*y*(c-1/1000)^2 ≤ x*y*(c-a i+|b i|)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hh 2) (mul_pos hx hy).le
    have hs := sq_nonneg (y*(a i-c) + x*|b i|)
    have he : (x+y)*(y*(a i-c)^2 + x*(b i)^2) =
        x*y*(c-a i+|b i|)^2 + (y*(a i-c)+x*|b i|)^2 := by
      rw [← sq_abs (b i)]; ring
    rw [he]
    exact hw.trans (le_add_of_nonneg_right hs)
  have hs := sum_le_sum (s := univ) (fun i _ => bd i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at hs
  have hu := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha hy.le) (mul_le_mul_of_nonneg_left hb hx.le))
    (add_pos hx hy).le
  have hv := mul_lt_mul_of_pos_left hk (mul_pos hx hy)
  linarith

theorem seven (a b : Fin 7 → ℝ)
    (ha : ∑ i, (a i - c)^2 ≤ (7/50)*(tau-1/13))
    (hb : ∑ i, (b i)^2 ≤ (169/2000)^2) :
    ∃ i, 1/1000 < a i - |b i| := by
  exact cut a b (29/2000) (169/2000) (by norm_num) (by norm_num)
    (ha.trans (by unfold tau; norm_num)) hb (by unfold c; norm_num)

theorem five (b : Fin 5 → ℝ) (hb : ∑ i, (b i)^2 ≤ (833/10000)^2) :
    ∃ i, 1/1000 < c - |b i| := by
  exact cut (fun _ => c) b (1/10000) (833/10000) (by norm_num) (by norm_num)
    (by simp) hb (by unfold c; norm_num)

#print axioms list_max
#print axioms residual
#print axioms residual_low
#print axioms residual_flat
#print axioms cut
#print axioms seven
#print axioms five
end Ququint

namespace Ququint
set_option maxHeartbeats 600000
open Finset

theorem scale_pair (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hu2 : c/2 ≤ u^2) (hv2 : c/2 ≤ v^2) :
    (u*v-c)^2*t ≤ ((u^2-c)^2+(v^2-c)^2)/2*t := by
  apply mul_le_mul_of_nonneg_right _ ht
  have hh : 0 ≤ (u+v)^2 - 2*c := by
    rcases le_total u v with h|h
    · nlinarith [mul_le_mul_of_nonneg_left h hu]
    · nlinarith [mul_le_mul_of_nonneg_right h hv]
  nlinarith [mul_nonneg (sq_nonneg (u-v)) hh]

/-- Squared entries of a contraction are doubly substochastic.
   This controls the cost of replacing the two scale factors by c. -/
theorem scale_budget {n : ℕ} (s : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hl : ∀ i, c/2 ≤ (s i)^2)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j ≤ 1)
    (hc : ∀ j, ∑ i, w i j ≤ 1) :
    ∑ i, ∑ j, (s i*s j-c)^2*w i j ≤ ∑ i, ((s i)^2-c)^2 := by
  let f (i : Fin n) := ((s i)^2-c)^2
  have ha : ∑ i, ∑ j, f i*w i j ≤ ∑ i, f i := by
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (hr i)
  have hb : ∑ i, ∑ j, f j*w i j ≤ ∑ j, f j := by
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (hc j)
  have h (i j : Fin n) : (s i*s j-c)^2*w i j ≤ (f i*w i j + f j*w i j) / 2 := by
    apply (scale_pair (s i) (s j) (w i j) (hs i) (hs j) (hw i j) (hl i) (hl j)).trans
    unfold f
    exact le_of_eq (by ring)
  have hd := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [← sum_div, sum_add_distrib] at hd
  linarith

theorem combined_low (m : ℝ) (hm : 0 ≤ m)
    (h : c * Real.sqrt m ≤ 169/2000 + 29/2000) :
    m < 7*(39/40)^2 := by
  unfold c at h
  nlinarith [Real.sq_sqrt hm, Real.sqrt_nonneg m]

theorem combined_flat (m : ℝ) (hm : 0 ≤ m) (h : c * Real.sqrt m ≤ 833/10000) :
    m < 5*(39/40)^2 := by
  unfold c at h
  nlinarith [Real.sq_sqrt hm, Real.sqrt_nonneg m]

theorem constants : c + Real.sqrt ((7/26)*25*(tau-1/13)) ≤ 7/50 ∧
    c-29/2000 > c/2 ∧ (c-29/2000)/40 > 1/1700 ∧
    (7/50)*(tau-1/13) ≤ (29/2000)^2 := by
  unfold c tau
  constructor
  · rw [← le_sub_iff_add_le']
    rw [Real.sqrt_le_iff]
    norm_num
  · norm_num

#print axioms scale_pair
#print axioms scale_budget
#print axioms combined_low
#print axioms combined_flat
#print axioms constants
end Ququint
