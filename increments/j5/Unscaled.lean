import RankMark

/-! No nonzero-row premise on the dual multipliers. Normalize positive
rows by their joint Frobenius lengths. Vanishing rows are handled separately. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.U117
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def rawFee (F : Twin I) (r : ℝ) (T N : SqM I) (z : I → ℂ) : ℝ :=
  T.trace.re + energy T (F.col 0) - r*a F*energy N z + energy N (F.col 1)

theorem rawFee_nonneg (F : Twin I) {r : ℝ} (hr : 0 ≤ r) (hs : a F+r ≤ 2)
    {T N : SqM I} (hn : N.PosSemidef) (hm : (T-N).PosSemidef)
    {z : I → ℂ} (hz : sqLen z = 1) : 0 ≤ rawFee F r T N z := by
  have ht : T.PosSemidef := by simpa using hm.add hn
  have he := energy_bound hn z
  rw [hz,mul_one] at he
  have he' := (Complex.nonneg_iff.mp hm.trace_nonneg).1
  rw [trace_sub,Complex.sub_re] at he'
  have ha : 0 ≤ a F := sqLen_nn _
  have h0 : r*a F ≤ 1 := by nlinarith [sq_nonneg (a F-r)]
  have hh := mul_le_of_le_one_left (energy_nonneg hn z) h0
  unfold rawFee
  linarith [energy_nonneg ht (F.col 0),energy_nonneg hn (F.col 1)]

omit [Fintype I] in
theorem gram_scale (P : Matrix I J ℂ) (V : Matrix I K ℂ) (s : ℝ) :
    gramSum (s • P) (s • V) = s^2 • gramSum P V := by
  simp only [gramSum,conjTranspose_smul,star_trivial, Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_add,sq]

theorem energy_scale (T : SqM I) (x : I → ℂ) (r : ℝ) : energy (r • T) x = r * energy T x := by
  rw [energy,energy,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]

def lengthRow (P : Matrix I J ℂ) (V : Matrix I K ℂ) : ℝ := √(‖P‖^2+‖V‖^2)

theorem length_sq (P : Matrix I J ℂ) (V : Matrix I K ℂ) :
    lengthRow P V ^ 2 = ‖P‖^2+‖V‖^2 := Real.sq_sqrt (by positivity)

theorem length_zero {P : Matrix I J ℂ} {V : Matrix I K ℂ} (h : lengthRow P V = 0) :
    P = 0 ∧ V = 0 := by
  have hh := length_sq P V
  rw [h] at hh
  constructor <;> apply norm_eq_zero.mp <;>
    nlinarith [sq_nonneg ‖P‖,sq_nonneg ‖V‖]

theorem normalize_len {P : Matrix I J ℂ} {V : Matrix I K ℂ} {s : ℝ}
    (he : lengthRow P V = s) (hs : 0 < s) :
    ‖s⁻¹ • P‖^2 + ‖s⁻¹ • V‖^2 = 1 := by
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),mul_pow]
  rw [← mul_add,← length_sq,he,← mul_pow,inv_mul_cancel₀ hs.ne',one_pow]

theorem normalized_fee {P : Matrix I J ℂ} {V : Matrix I K ℂ} {s : ℝ}
    (he : lengthRow P V = s) (hs : 0 < s) (N : SqM I) (F : Twin I)
    (r : ℝ) (z : I → ℂ) :
    s^2 * feeRow F r (gramSum (s⁻¹ • P) (s⁻¹ • V)) ((s⁻¹)^2 • N) z =
    rawFee F r (gramSum P V) N z := by
  have ht : (gramSum P V).trace.re = s^2 := by
    rw [gramSum,trace_add,gram_trace,gram_trace,Complex.add_re,Complex.ofReal_re,
      Complex.ofReal_re,← length_sq,he]
  rw [feeRow,rawFee,ht,gram_scale,energy_scale,energy_scale,energy_scale]
  field_simp

omit [Fintype I] in
theorem gram_nonneg_scaled {P : Matrix I J ℂ} {V : Matrix I K ℂ} (s : ℝ)
    {N : SqM I} (hm : (gramSum P V - N).PosSemidef) :
    (gramSum (s • P) (s • V) - s^2 • N).PosSemidef := by
  rw [gram_scale,← smul_sub]
  exact hm.smul (sq_nonneg s)

theorem dual_unscaled (F G : Twin I) {r : ℝ} (hr : 0 < r)
    (ha : 0 < a G) (hab : a G ≤ a F) (hh : ‖perturbGram F G r‖^2 ≤ 4)
    (P₀ P₁ : Matrix I J ℂ) (V₀ V₁ : Matrix I K ℂ)
    {N₀ N₁ : SqM I} (hn0 : N₀.PosSemidef) (hn1 : N₁.PosSemidef)
    (hm0 : (gramSum P₀ V₀ - N₀).PosSemidef)
    (hm1 : (gramSum P₁ V₁ - N₁).PosSemidef)
    {z : I → ℂ} (hz : sqLen z = 1) :
    0 ≤ rawFee F r (gramSum P₀ V₀) N₀ z + rawFee G r (gramSum P₁ V₁) N₁ z +
      2*((F*Gᴴ)*(P₀*P₁ᴴ+V₁*V₀ᴴ)ᴴ).trace.re := by
  have hs := (basic_budget hh).1
  have hP := rawFee_nonneg F hr.le (by linarith) hn0 hm0 hz
  have hQ := rawFee_nonneg G hr.le (by linarith) hn1 hm1 hz
  let s := lengthRow P₀ V₀
  let t := lengthRow P₁ V₁
  rcases (Real.sqrt_nonneg (‖P₀‖^2+‖V₀‖^2)).eq_or_lt with h|hs0
  · obtain ⟨hp,hv⟩ := length_zero (P := P₀) (V := V₀) h.symm
    simpa only [hp,hv,conjTranspose_zero, Matrix.zero_mul,Matrix.mul_zero,add_zero,
      trace_zero,Complex.zero_re,mul_zero] using add_nonneg hP hQ
  rcases (Real.sqrt_nonneg (‖P₁‖^2+‖V₁‖^2)).eq_or_lt with h|ht0
  · obtain ⟨hp,hv⟩ := length_zero (P := P₁) (V := V₁) h.symm
    simpa only [hp,hv,conjTranspose_zero, Matrix.zero_mul,Matrix.mul_zero,add_zero,
      trace_zero,Complex.zero_re,mul_zero] using add_nonneg hP hQ
  change 0 < s at hs0
  change 0 < t at ht0
  have h := normalized_dual F G hr ha hab hh (s⁻¹ • P₀) (t⁻¹ • P₁)
    (s⁻¹ • V₀) (t⁻¹ • V₁) (normalize_len rfl hs0) (normalize_len rfl ht0)
    (hn0.smul (sq_nonneg (s⁻¹))) (hn1.smul (sq_nonneg (t⁻¹)))
    (gram_nonneg_scaled _ hm0) (gram_nonneg_scaled _ hm1) hz s t
  rw [normalized_fee rfl hs0,normalized_fee rfl ht0] at h
  have he : (s⁻¹ • P₀)*(t⁻¹ • P₁)ᴴ + (t⁻¹ • V₁)*(s⁻¹ • V₀)ᴴ =
      (s⁻¹*t⁻¹) • (P₀*P₁ᴴ + V₁*V₀ᴴ) := by
    simp only [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,smul_add,mul_comm (t⁻¹) (s⁻¹)]
  rw [he,conjTranspose_smul,star_trivial,Matrix.mul_smul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,← mul_assoc (2*s*t),show 2*s*t*(s⁻¹*t⁻¹) = 2 by field_simp] at h
  exact h

#print axioms dual_unscaled
end Qutrit.U117
