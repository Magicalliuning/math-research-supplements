import Mathlib

/- Local scalar and matrix identities for the price recovery theorem.
The finite tables, spectral calculus, and four-setting equivalence are separate. -/
namespace Recovery
open Matrix
noncomputable def F : ℝ := 891/1000
noncomputable def a : ℝ := F^2 - 1/4
noncomputable def f (x : ℝ) := F + (x^2 - 1/4)/(2*F)
noncomputable def clip (x : ℝ) := min (f x - |x| - 61/200) ((f x ^ 2 - x^2 - a)/(f x + |x|))

theorem identity (x : ℝ) :
    f x ^ 2 - x ^ 2 - a = (x ^ 2 - 1/4)^2/(4*F^2) ∧
    f x - |x| = (a + (|x|-F)^2)/(2*F) := by
  constructor
  · unfold a f F
    ring
  · unfold a f F
    rw [sub_sq, sq_abs]
    ring

theorem scalar_clip (x t : ℝ) (ht : |t| = |x|) :
    0 ≤ clip x ∧ 61/200 ≤ f x - clip x - t ∧
    a ≤ (f x - clip x - t)*(f x + t) := by
  have hn : 0 ≤ f x ^ 2 - x^2 - a := by
    rw [(identity x).1]
    unfold F
    positivity
  have hp : 61/200 < f x - |x| := by
    rw [(identity x).2]
    apply (lt_div_iff₀ (by unfold F; norm_num : (0:ℝ) < 2*F)).2
    exact lt_of_lt_of_le (show (61:ℝ)/200*(2*F) < a by unfold a F; norm_num)
      (le_add_of_nonneg_right (sq_nonneg _))
  have hpos : 0 < f x + |x| := by linarith [abs_nonneg x]
  have ht1 : t ≤ |x| := ht ▸ le_abs_self t
  have ht2 : t^2 = x^2 := by rw [← sq_abs t, ht, sq_abs]
  have hc : 0 ≤ clip x := le_min (by linarith) (div_nonneg hn hpos.le)
  have hlow : clip x ≤ f x - |x| - 61/200 := min_le_left _ _
  have hhigh : clip x * (f x + |x|) ≤ f x ^ 2 - x^2 - a :=
    (le_div_iff₀ hpos).mp (min_le_right _ _)
  refine ⟨hc, by linarith, ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left ht1 hc, hhigh, ht2]

theorem pair_payment (old donor bare gain mass : ℝ)
    (ho : bare ≤ old) (hd : bare + (8/3)*gain + mass/200 ≤ donor) :
    bare + gain + (3/1600)*mass ≤ (5*old + 3*donor)/8 := by
  linarith only [ho,hd]

theorem variance (old c mean mass s d f0 y : ℝ)
    (h : y + (3/1600)*mass ≤ (5*old+3*(4*f0+d*mean-c))/8)
    (h₀ : old ≤ s) (hy : s < y) :
    s - 4*f0 + c + mass/200 < d*mean := by
  linarith only [h,h₀,hy]

theorem projected_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P W : Matrix ι ι ℝ) (h : P * P = P) (d δ : ℝ) :
    let H := d • (P*W + W*P) + (2*δ-d) • (P*W*P)
    P*H*P = (d+2*δ) • (P*W*P) ∧
    (1-P)*H*P = d • ((1-P)*W*P) := by
  dsimp
  constructor
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc, h]
    simp only [Matrix.mul_assoc, h]
    module
  · simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h]
    simp only [Matrix.mul_assoc, h]
    module

#print axioms identity
#print axioms scalar_clip
#print axioms pair_payment
#print axioms variance
#print axioms projected_formula
end Recovery
