import Mathlib

namespace YangMillsBondPeak
open Finset
noncomputable section

/-- The insertion at separation zero is a separate two-mark contact.
The sum below runs over the remaining separations of a periodic bond. -/
def separated (n : ℕ) (q : ℝ) (z : ℂ) : ℂ :=
  z * ∑ j ∈ range n, ((q : ℂ) * z) ^ j

theorem geometric_identity (n : ℕ) (q : ℝ) (z : ℂ) (hz : z^(n+1)=1) :
    separated n q z * (1-(q : ℂ)*z) = z-(q : ℂ)^n := by
  have h := geom_sum_mul ((q : ℂ)*z) n
  unfold separated
  calc
    _ = -(z * ((∑ j ∈ range n, ((q : ℂ) * z)^j) * ((q : ℂ)*z-1))) := by ring
    _ = -(z * (((q : ℂ)*z)^n-1)) := by rw [h]
    _ = z - (q : ℂ)^n * z^(n+1) := by rw [mul_pow, pow_succ]; ring
    _ = _ := by rw [hz, mul_one]

def denom (q c : ℝ) : ℝ := 1-2*q*c+q^2

theorem real_weight (n : ℕ) (q : ℝ) (z : ℂ) (hz : z^(n+1)=1)
    (unitCircle : z.re^2 + z.im^2=1) :
    (separated n q z).re * denom q z.re =
      (1+q^(n+1))*z.re-(q+q^n) := by
  have h := geometric_identity n q z hz
  let u := separated n q z
  change u * (1-(q : ℂ)*z) = z-(q : ℂ)^n at h
  have ha := congrArg Complex.re h
  have hb := congrArg Complex.im h
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] at ha hb
  unfold denom
  change u.re * _ = _
  rw [pow_succ]
  linear_combination (1-q*z.re)*ha - (q*z.im)*hb - u.re*q^2*unitCircle - q*unitCircle

theorem denom_pos {q c : ℝ} (hq : 0≤q) (h1 : q<1) (hc : c≤1) :
    0 < denom q c := by
  have h := sq_pos_of_pos (sub_pos.mpr h1)
  unfold denom
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hc)]

/-- A geometric component of a reflected bond is monotone in cos(k).
The q=0 endpoint is included if n>=1. Equal eigenvalues are separate. -/
theorem component_mono (n : ℕ) {q a b : ℝ} (hq : 0≤q) (h1 : q<1)
    (hab : a≤b) (hb : b≤1) :
    ((1+q^(n+1))*a-(q+q^n))/denom q a ≤
    ((1+q^(n+1))*b-(q+q^n))/denom q b := by
  apply (div_le_div_iff₀ (denom_pos hq h1 (hab.trans hb)) (denom_pos hq h1 hb)).mpr
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab)
      (sub_nonneg.mpr (show q^(n+1) ≤ 1 from pow_le_one₀ hq h1.le)))
      (sub_nonneg.mpr (show q^2 ≤ 1 from pow_le_one₀ hq h1.le))
  unfold denom
  rw [pow_succ q n] at *
  nlinarith only [h]

theorem reflected_peak {I : Type*} (s : Finset I) (w c : I → ℝ)
    (hw : ∀ i∈s, 0≤w i) (hc : ∀ i∈s, c i≤1) (contact : ℝ) :
    contact + ∑ i∈s, w i*c i ≤ contact + ∑ i∈s, w i := by
  exact add_le_add_right (sum_le_sum fun i hi =>
    mul_le_of_le_one_right (hw i hi) (hc i hi)) contact

end
end YangMillsBondPeak
