import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic

namespace YangMillsTaylorTransfer
noncomputable section
variable {A : Type*} [NormedRing A]

/-- Taking norms of a pointwise kernel comparison on absolute-value tests
costs no factor depending on the size of the positive Perron eigenvalue. -/
theorem relative_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T Q : E →L[ℝ] E) (modulus : E → E) (isometric : ∀ f, ‖modulus f‖ = ‖f‖)
    {ε : ℝ} (he : 0 ≤ ε) (dom : ∀ f, ‖(T-Q) f‖ ≤ ε*‖T (modulus f)‖) :
    ‖T-Q‖ ≤ ε*‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg he (norm_nonneg _))
  intro f
  calc
    _ ≤ ε*‖T (modulus f)‖ := dom f
    _ ≤ ε*(‖T‖*‖modulus f‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) he
    _ = _ := by rw [isometric, mul_assoc]

/-- A relative error on two raw transfer operators gives an absolute
error on their Perron-normalized versions in the same Hilbert space. -/
theorem normalize [NormedAlgebra ℝ A] {a b : A} {rootA rootB ε : ℝ} (hroot : 0 < rootA) (hb : ‖b‖ ≤ 1)
    (hε : 0 ≤ ε) (raw : ‖rootA • a-rootB • b‖ ≤ ε*rootA)
    (roots : |rootA-rootB| ≤ ε*rootA) : ‖a-b‖ ≤ 2*ε := by
  have id : rootA • (a-b) = (rootA • a-rootB • b) + (rootB-rootA) • b := by
    rw [smul_sub,sub_smul]; abel
  have h := norm_add_le (rootA • a-rootB • b) ((rootB-rootA) • b)
  rw [← id, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hroot,abs_sub_comm rootB rootA] at h
  have hm := mul_le_mul roots hb (norm_nonneg _) (mul_nonneg hε hroot.le)
  exact (le_of_mul_le_mul_left (by nlinarith : rootA*‖a-b‖ ≤ rootA*(2*ε)) hroot)

theorem telescoping [NormOneClass A] {a b : A} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have id : a^(n+1)-b^(n+1) = (a^n-b^n)*a+b^n*(a-b) := by noncomm_ring
    have hbn : ‖b^n‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hb)
    rw [id]
    calc
      _ ≤ ‖(a^n-b^n)*a‖+‖b^n*(a-b)‖ := norm_add_le _ _
      _ ≤ ‖a^n-b^n‖*‖a‖+‖b^n‖*‖a-b‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ n*‖a-b‖ + ‖a-b‖ := by
        have h₁ := mul_le_mul_of_nonneg_left ha (norm_nonneg (a^n-b^n))
        have h₂ := mul_le_mul_of_nonneg_right hbn (norm_nonneg (a-b))
        linarith
      _ = _ := by push_cast; ring

/-- B represents the spatial three-shift stencil with norm at most two. -/
theorem shifted_error [NormOneClass A] {a b B : A} {ε : ℝ} (n : ℕ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hB : ‖B‖ ≤ 2) (herr : ‖a-b‖ ≤ 2*ε) :
    ‖a^n*B-b^n*B‖ ≤ 4*n*ε := by
  rw [← sub_mul]
  calc
    _ ≤ ‖a^n-b^n‖*‖B‖ := norm_mul_le _ _
    _ ≤ (n*‖a-b‖)*2 := mul_le_mul (telescoping ha hb n) hB (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α := ℝ) n)]

end
end YangMillsTaylorTransfer
