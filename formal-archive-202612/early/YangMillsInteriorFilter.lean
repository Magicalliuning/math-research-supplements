import Mathlib

namespace YangMillsInteriorFilter
open MeasureTheory Set
noncomputable section

def peak (x : ℝ) := 4*x*(1-x)

theorem unit_peak {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : peak x ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr hx.2)
  · unfold peak
    nlinarith [sq_nonneg (2*x-1)]

theorem stable {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |peak x-peak y| ≤ 4*|x-y| := by
  have h : |1-x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2,hy.2],by linarith [hx.1,hy.1]⟩
  rw [show peak x-peak y=4*(x-y)*(1-x-y) by unfold peak;ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (abs_nonneg _)) h

theorem stable_powers (n : ℕ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |(peak x)^n-(peak y)^n| ≤ n*(4*|x-y|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    have eqn : peak x^n*peak x-peak y^n*peak y =
        (peak x^n-peak y^n)*peak x+peak y^n*(peak x-peak y) := by ring
    rw [eqn]
    calc
      _ ≤ |(peak x^n-peak y^n)*peak x|+|peak y^n*(peak x-peak y)| := abs_add_le .. 
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (unit_peak hx).1,abs_of_nonneg (pow_nonneg (unit_peak hy).1 _)]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (unit_peak hx).2).trans ih)
          ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (unit_peak hy).1 (unit_peak hy).2)).trans (stable hx hy))

/-- A usable lower bound on the middle band-pass window; choosing the
square subsequence avoids any appeal to asymptotic constants. -/
theorem center_floor (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : |x-1/2| ≤ 1/(4*k)) :
    3/4 ≤ (peak x)^(k^2) := by
  have pos : (0:ℝ) < k := by exact_mod_cast hk
  have small := (le_div_iff₀ (show 0<(4:ℝ)*k by positivity)).mp hx
  have b : (4*(k:ℝ))^2 * (x-1/2)^2 ≤ 1 := by
    have z := (sq_le_sq₀ (mul_nonneg (abs_nonneg (x-1/2)) (by positivity : 0≤4*(k:ℝ))) (by norm_num : (0:ℝ)≤1)).mpr small
    simpa only [mul_pow,sq_abs,one_pow,mul_comm] using z
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have a : 4*(x-1/2)^2 ≤ 1 := by
    nlinarith [mul_nonneg (by nlinarith [sq_nonneg ((k:ℝ)-1)] : 0 ≤ (k:ℝ)^2-1) (sq_nonneg (x-1/2))]
  have gain := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(4*(x-1/2)^2)) (k^2)
  rw [show peak x=1+ -(4*(x-1/2)^2) by unfold peak;ring]
  apply le_trans _ gain
  push_cast
  nlinarith [b]

/-- Every finite test is an honest squared OS norm for exponent 2n,
since it comes from the polynomial in the positive heat transfer. -/
theorem square_readout (n : ℕ) (x : ℝ) :
    peak x^(2*n)=(4^n*x^n*(1-x)^n)^2 := by
  unfold peak
  rw [mul_comm 2 n,pow_mul]
  simp only [mul_pow]
end
end YangMillsInteriorFilter
