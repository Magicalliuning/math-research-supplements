import Mathlib

namespace Incidence04
open Finset
set_option maxHeartbeats 420000

theorem five_signs (a b c d e : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) :
    1 ≤ |a+b+c+d+e| := by
  have ho : (a+b+c+d+e) % 2 = 1 := by omega
  rw [le_abs]
  omega

theorem square_trade (y : ℝ) (hy : 0 ≤ y) :
    |y-1|^2 ≤ (y^2-1)^2 ∧ 2*|y-1| ≤ |y^2-1| + |y-1|^2 := by
  have h : |y^2-1| = |y-1| * (y+1) := by
    rw [show y^2-1=(y-1)*(y+1) by ring, abs_mul, abs_of_nonneg (show 0 ≤ y+1 by linarith)]
  have h' : |y-1| ≤ |y^2-1| := by
    rw [h]
    nlinarith [abs_nonneg (y-1)]
  constructor
  · rw [← sq_abs (y^2-1)]
    exact pow_le_pow_left₀ (abs_nonneg _) h' 2
  · rw [h]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (y-1)) (abs_nonneg (y-1))]

theorem count_negative (K N : ℕ) (t2 d sumv sumd r : ℝ)
    (ho : 0 ≤ 1 + 4/26*(2*t2-156)) (hd : d ≤ 4)
    (hk : t2 ≤ (K:ℝ)+sumv/4+d/4) (hv : sumv < 25)
    (hs : (K:ℝ)-2*(N:ℝ) ≤ 6*r+sumd/4) (hr : r < 51/10) (he : sumd < 27) :
    16 ≤ N := by
  have hk' : 68 ≤ K := by
    by_contra! h
    have hi : (K:ℝ) ≤ 67 := by exact_mod_cast (show K ≤ 67 by omega)
    linarith
  by_contra! h
  have hi : (N:ℝ) ≤ 15 := by exact_mod_cast (show N ≤ 15 by omega)
  have hj : (68:ℝ) ≤ K := by exact_mod_cast hk'
  linarith

/-- Parseval for the conditional logical state is the input hh.
    Each of the 24 cosets gives a cost of at least 1 before rounding. -/
theorem conditional (x d : Fin 24 → ℝ) (L r : ℝ) (hl : 0 ≤ L) (hr : r < 51/10)
    (hh : ∑ i, x i ^ 2 = 4*L^2) (hc : ∀ i, 1 ≤ d i + x i)
    (e : ℝ) (he : L ≤ r-4+e) : 13 < (∑ i, d i) + 10*e := by
  have hv : (∑ i, x i)^2 ≤ 24*∑ i, x i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 24))
      (fun _ => (1:ℝ)) x
  rw [hh] at hv
  have ht : ∑ i, x i ≤ 10*L := by nlinarith [sq_nonneg L]
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  rw [Finset.sum_add_distrib] at hf
  norm_num at hf
  linarith

/-- W has one copy per nonzero label, four per projective point. -/
theorem aggregate {I : Type*} [Fintype I] (W d v : I → ℝ) (N : ℝ)
    (hn : 16 ≤ N) (hw : ∀ i, 0 ≤ W i) (hu : ∀ i, W i ≤ N+9)
    (hs : ∀ i, 2*d i ≤ |v i| + d i ^ 2)
    (hW : ∑ i, W i^2 ≤ 4*(196*N+9*N^2))
    (hD : ∑ i, d i^2 ≤ 4) (hV : ∑ i, v i^2 ≤ 4) :
    (∑ i, W i * d i) < 13*N := by
  have hw2 : (∑ i, W i^2) ≤ 85*N^2 := by
    nlinarith [mul_nonneg (show 0 ≤ N by linarith) (show 0 ≤ N-16 by linarith)]
  have hv2 : (∑ i, |v i|^2) ≤ 4 := by simpa only [sq_abs] using hV
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ W (fun i => |v i|)
  have h1 : (∑ i, W i * |v i|)^2 ≤ 85*N^2*4 :=
    hh.trans (mul_le_mul hw2 hv2 (by positivity) (by positivity))
  have h2 : ∑ i, W i * |v i| ≤ 19*N := by
    nlinarith [sq_nonneg N]
  have h3 : ∑ i, 2*(W i*d i) ≤ ∑ i, (W i*|v i| + (N+9)*d i^2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_le_mul_of_nonneg_left (hs i) (hw i),
      mul_le_mul_of_nonneg_right (hu i) (sq_nonneg (d i))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ N+9 by linarith)]

#print axioms five_signs
#print axioms square_trade
#print axioms count_negative
#print axioms conditional
#print axioms aggregate
end Incidence04
