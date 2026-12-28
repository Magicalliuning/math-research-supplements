import Mathlib

/-!
Local arithmetic for complementary-colour replacement.
The normalized t^j layer in the note is divided by choose n j.
The code does not assume or enumerate a graph universe.
-/
namespace TwinColour

/-- Uniform loss after excluding one admissible mixed subset per centre. -/
theorem missing_mask {a b a' b' δ : ℝ} (l j : ℕ)
    (ha : 0 ≤ a') (hb : 0 ≤ b')
    (hu : a' ≤ (1-δ)*a) (hv : b' ≤ (1-δ)*b) :
    a'^l*b'^j ≤ (1-δ)^(l+j)*(a^l*b^j) := by
  calc
    _ ≤ ((1-δ)*a)^l*((1-δ)*b)^j :=
      mul_le_mul (pow_le_pow_left₀ ha hu l) (pow_le_pow_left₀ hb hv j)
        (pow_nonneg hb _) (pow_nonneg (ha.trans hu) _)
    _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

/-- If δ = 1/m, each block of m centres pays a factor at most 1/2. -/
theorem loss_block {m : ℕ} (hm : 1 ≤ m) :
    (1 - (m:ℝ)⁻¹)^m ≤ 1/2 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hu : (m:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  have hv : 0 ≤ (m:ℝ)⁻¹ := by positivity
  have hd : (2:ℝ) ≤ (1+(m:ℝ)⁻¹)^m := by
    have H := one_add_mul_le_pow (show -2 ≤ (m:ℝ)⁻¹ by linarith) m
    rw [mul_inv_cancel₀ hp.ne'] at H
    linarith
  have hw : (1 - (m:ℝ)⁻¹) * (1 + (m:ℝ)⁻¹) ≤ 1 := by nlinarith [sq_nonneg (m:ℝ)⁻¹]
  have hs := pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hu) (by linarith)) hw (n:=m)
  rw [mul_pow] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hd (pow_nonneg (sub_nonneg.mpr hu) m)]

/-- A triangular elimination step, after all finer partitions. -/
theorem triangular {ι : Type*} (F : Finset ι) (c v : ι → ℝ)
    (A W R M B : ℝ) (hB : 0 ≤ B)
    (he : W ≤ A) (hr : 0 ≤ R)
    (hbudget : R + (A-W) + (F.card:ℝ)*B*M ≤ A)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ B)
    (hv : ∀ i ∈ F, 0 ≤ v i ∧ v i ≤ M) :
    W - R - ∑ i ∈ F, c i * v i ∈ Set.Icc (0:ℝ) A := by
  have hus : (∑ i ∈ F, c i * v i) ≤ (F.card:ℝ)*B*M := by
    have h := Finset.sum_le_sum (s:=F) (fun i hi =>
      mul_le_mul (hc i hi).2 (hv i hi).2 (hv i hi).1 hB)
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at h
    exact h
  have hls : 0 ≤ ∑ i ∈ F, c i * v i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hc i hi).1 (hv i hi).1)
  exact ⟨by linarith,by linarith⟩

/-- d=3. Exact residuals after paths and the triangle. -/
theorem three_residuals (a b h u : ℝ) :
    (a-3*u-3*h*u = a-3*(h+1)*u) ∧
    ((b-a-(1+3*h)*u) - (a-3*(h+1)*u) = b-2*a+2*u) := by
  constructor <;> ring

/-- For n>=4 each individual binomial layer of (1+4x)^n - 2(1+3x)^n
is nonnegative at x=1/2+t. Here l=n-j. -/
theorem three_shift (l j : ℕ) (h : 4 ≤ l+j) :
    2*((5:ℝ)/2)^l*3^j ≤ 3^l*4^j := by
  have h1 : (2:ℝ) ≤ (6/5:ℝ)^(l+j) := by
    have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6/5) h
    exact le_trans (by norm_num) z
  calc
    _ ≤ (6/5:ℝ)^(l+j)*(5/2)^l*3^j := by gcongr
    _ = ((6/5:ℝ)*(5/2))^l*((6/5)*3)^j := by rw [pow_add,mul_pow,mul_pow]; ring
    _ ≤ _ := by gcongr <;> norm_num

/-- Rank-preserving swap cancellation, no absolute values in the paired sum. -/
theorem swap_zero {ι : Type*} (D : Finset ι) (f : ι → ι) (w s : ι → ℝ)
    (hf : ∀ i ∈ D, f i ∈ D) (hff : ∀ i ∈ D, f (f i) = i)
    (hw : ∀ i ∈ D, w (f i) = w i) (hs : ∀ i ∈ D, s (f i) = -s i) :
    ∑ i ∈ D, w i * s i = 0 := by
  have e : (∑ i ∈ D, w i * s i) = ∑ i ∈ D, -(w i * s i) := by
    apply Finset.sum_bij' (fun i _ => f i) (fun i _ => f i) hf hf hff hff
    intro i hi
    rw [hw i hi,hs i hi]
    ring
  rw [Finset.sum_neg_distrib] at e
  linarith

#print axioms missing_mask
#print axioms loss_block
#print axioms triangular
#print axioms three_residuals
#print axioms three_shift
#print axioms swap_zero
end TwinColour
