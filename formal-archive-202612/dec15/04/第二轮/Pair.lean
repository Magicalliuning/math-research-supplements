import Mathlib
namespace Joint04
open Finset
set_option maxHeartbeats 600000
noncomputable def signBit (x : ℝ) : ℕ := if x ≥ 0 then 1 else 0

theorem bit_error (x : ℝ) :
    |x - (2 * (signBit x : ℝ) - 1)| = abs (|x| - 1) := by
  unfold signBit
  split_ifs with h
  · rw [abs_of_nonneg h]; norm_num
  · rw [abs_of_neg (lt_of_not_ge h)]
    norm_num
    rw [← abs_neg (x+1)]
    congr 1
    ring

theorem parity_cost (x : Fin 312 → ℝ) (hx : ∑ i, x i = -13) :
    1 ≤ ∑ i, abs (|x i| - 1) := by
  let n := ∑ i, signBit (x i)
  have hn : ∑ i, (signBit (x i) : ℝ) = (n:ℝ) := by unfold n; push_cast; rfl
  have h := abs_sum_le_sum_abs (fun i => x i - (2*(signBit (x i):ℝ)-1)) univ
  simp only [bit_error, sum_sub_distrib, hx, ← mul_sum, hn, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h
  refine le_trans ?_ h
  by_cases hh : n ≤ 149
  · have hr : (n:ℝ) ≤ 149 := by exact_mod_cast hh
    apply le_trans _ (le_abs_self _); linarith
  · have ht : 150 ≤ n := by omega
    have hr : 150 ≤ (n:ℝ) := by exact_mod_cast ht
    apply le_trans _ (neg_le_abs _); linarith

theorem pair_cost (x u v : Fin 312 → ℝ) (M : ℝ)
    (hx : ∑ i, x i = -13)
    (hv : ∀ i, 0 ≤ v i) (hm : 0 ≤ M)
    (hu : ∑ i, (u i)^2 ≤ M^2)
    (hid : ∀ i, (x i)^2 - 1 = u i - v i) :
    2 ≤ Real.sqrt 312 * M + (∑ i, v i) + (M+∑ i, v i)^2 := by
  have hs : ∑ i, |u i| ≤ Real.sqrt 312 * M := by
    have hp := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 312 => (1:ℝ)) (fun i => |u i|)
    simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hp
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact hp.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hsq : ∑ i, (abs (|x i| - 1))^2 ≤ (M+∑ i, v i)^2 := by
    have hpoint (i : Fin 312) : abs (|x i| - 1) ≤ |u i| + v i := by
      have he : abs (|x i| - 1) * (|x i|+1) = |u i - v i| := by
        rw [← abs_of_nonneg (show 0 ≤ |x i|+1 by positivity), ← abs_mul]
        congr 1
        nlinarith [sq_abs (x i), hid i]
      have hh := abs_sub (u i) (v i)
      rw [abs_of_nonneg (hv i)] at hh
      nlinarith [mul_nonneg (abs_nonneg (|x i|-1)) (abs_nonneg (x i))]
    have hh (i : Fin 312) : (abs (|x i| - 1))^2 ≤
        (u i)^2 + 2*M*v i + (∑ j, v j)*v i := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpoint i) 2
      have h2 : (u i)^2 ≤ M^2 :=
        (single_le_sum (f := fun j => (u j)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hu
      have h3 : |u i| ≤ M := by apply le_of_sq_le_sq _ hm; rwa [sq_abs]
      have h4 := single_le_sum (f := v) (fun j _ => hv j) (mem_univ i)
      nlinarith [sq_abs (u i), mul_le_mul_of_nonneg_right h3 (hv i),
        mul_le_mul_of_nonneg_right h4 (hv i)]
    have ha := sum_le_sum (s := univ) (fun i _ => hh i)
    simp only [sum_add_distrib, ← mul_sum] at ha
    nlinarith
  have hh (i : Fin 312) : 2*abs (|x i| - 1) ≤ |u i| + v i + (abs (|x i| - 1))^2 := by
    rw [sq_abs]
    rcases le_total 1 |x i| with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [hid i, sq_abs (x i), le_abs_self (u i), hv i]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [hid i, sq_abs (x i), neg_le_abs (u i)]
  have hd := sum_le_sum (s := univ) (fun i _ => hh i)
  simp only [sum_add_distrib, ← mul_sum] at hd
  linarith [parity_cost x hx]

theorem flat_threshold (e : ℝ) (he : 0 ≤ e)
    (hp : 2 ≤ Real.sqrt 312 * Real.sqrt (8450*e) + (Real.sqrt (8450*e))^2) :
    1/670000 < e := by
  rw [← Real.sqrt_mul (by norm_num), Real.sq_sqrt (by positivity)] at hp
  by_contra! hf
  have hm : Real.sqrt (312*(8450*e)) < 1987/1000 := by
    apply (Real.sqrt_lt (by positivity) (by norm_num)).mpr
    linarith
  linarith

theorem near_threshold (M I : ℝ) (hm : 0 ≤ M) (hi : 0 ≤ I) (hb : M ≤ 76/1000)
    (hp : 2 ≤ Real.sqrt 312 * M + I + (M+I)^2) : 2/5 < I := by
  by_contra! h
  have hs : Real.sqrt 312 ≤ 18 := by rw [Real.sqrt_le_iff]; norm_num
  have hu : (M+I)^2 ≤ (76/1000+2/5 : ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (add_le_add hb h) 2
  linarith [mul_le_mul_of_nonneg_right hs hm]

theorem positive_curvature (E I H : ℝ) (hi : 2/5 < I) (hc : I ≤ 547560*E)
    (hh : 2*E - (1/10^12 + 2/5/10^6 + 3*(28/100)/10^6) ≤ H/8) :
    1/600000 < H := by linarith

#print axioms bit_error
#print axioms parity_cost
#print axioms pair_cost
#print axioms flat_threshold
#print axioms near_threshold
#print axioms positive_curvature
end Joint04

namespace Joint04
open Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 600000

/-- Complex paired-overlap version. The weight 26 is built into t.
    Parseval gives the real part of the first moment. -/
theorem complex_cost (t : Fin 312 → ℂ) (M : ℝ)
    (hs : ∑ i, (t i).re = -13)
    (hm : 0 ≤ M) (hu : ∑ i, (normSq (t i)-1)^2 ≤ M^2) :
    2 ≤ Real.sqrt 312 * M + (∑ i, (t i).im^2) + (M+∑ i, (t i).im^2)^2 := by
  exact pair_cost (fun i => (t i).re) (fun i => normSq (t i)-1)
    (fun i => (t i).im^2) M hs (fun i => sq_nonneg _) hm hu
    (fun i => by rw [normSq_apply]; ring)

theorem aligned_gap (t : Fin 312 → ℂ) (e : ℝ) (he : 0 ≤ e)
    (hs : ∑ i, (t i).re = -13)
    (hi : ∀ i, (t i).im = 0)
    (hu : ∑ i, (normSq (t i)-1)^2 = 8450*e) :
    1/670000 < e := by
  apply flat_threshold e he
  have h := complex_cost t (Real.sqrt (8450*e)) hs (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by positivity), hu])
  simpa [hi] using h

theorem near_orthogonal (t : Fin 312 → ℂ) (M E H : ℝ)
    (hs : ∑ i, (t i).re = -13) (hm : 0 ≤ M) (hb : M ≤ 76/1000)
    (hu : ∑ i, (normSq (t i)-1)^2 ≤ M^2)
    (hc : ∑ i, (t i).im^2 ≤ 547560*E)
    (hh : 2*E - (1/10^12 + 2/5/10^6 + 3*(28/100)/10^6) ≤ H/8) :
    1/600000 < H := by
  have h := complex_cost t M hs hm hu
  have hi := near_threshold M _ hm (sum_nonneg (fun i _ => sq_nonneg _)) hb h
  exact positive_curvature _ _ _ hi hc hh

#print axioms complex_cost
#print axioms aligned_gap
#print axioms near_orthogonal
end Joint04
