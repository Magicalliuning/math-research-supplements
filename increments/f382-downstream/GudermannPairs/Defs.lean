module

public import F382.Hilbert7
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
Gudermann pairs as in Jesse D. Wei and Guo Wei, arXiv:2612.03572v1, §6.
We use the positive real branch and the scaled value z_r, not an integral definition of C_r.
-/

@[expose] public noncomputable section

namespace GudermannPairs

open Complex (I)

def gd (y : ℝ) : ℝ := Real.arctan (Real.sinh y)

def IsGudermannPair (x y : ℝ) : Prop := 0 < y ∧ x = gd y

def scaledMoment (r : ℕ) (y : ℝ) : ℝ := -y * (Real.pi / 2) ^ (2 * r)

theorem sin_gd (y : ℝ) : Real.sin (gd y) = Real.tanh y := by
  rw [gd, Real.sin_arctan, Real.tanh_eq_sinh_div_cosh]
  have hsq : 1 + Real.sinh y ^ 2 = Real.cosh y ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq y]
  rw [hsq, Real.sqrt_sq (Real.cosh_pos y).le]

theorem cos_gd (y : ℝ) : Real.cos (gd y) = (Real.cosh y)⁻¹ := by
  rw [gd, Real.cos_arctan]
  have hsq : 1 + Real.sinh y ^ 2 = Real.cosh y ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq y]
  rw [hsq, Real.sqrt_sq (Real.cosh_pos y).le, one_div]

theorem tan_gd (y : ℝ) : Real.tan (gd y) = Real.sinh y :=
  Real.tan_arctan _

theorem gd_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < gd y :=
  Real.arctan_pos.mpr (Real.sinh_pos_iff.mpr hy)

theorem gd_lt_pi_div_two (y : ℝ) : gd y < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

theorem inverse_gd (y : ℝ) :
    Real.log ((Real.cos (gd y))⁻¹ + Real.tan (gd y)) = y := by
  rw [cos_gd, inv_inv, tan_gd, Real.cosh_eq, Real.sinh_eq,
    show (Real.exp y + Real.exp (-y)) / 2 + (Real.exp y - Real.exp (-y)) / 2 =
      Real.exp y by ring, Real.log_exp]

theorem I_alg : IsAlgebraic ℚ I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

/-- The two exponentials are linked by a rational function over ℚ(i).
This avoids any division by a vanishing trigonometric factor. -/
theorem exp_ix_mem {x y : ℝ} (h : IsGudermannPair x y)
    (K : IntermediateField ℚ ℂ) (hi : I ∈ K) (he : Complex.exp (y : ℂ) ∈ K) :
    Complex.exp (I * (x : ℂ)) ∈ K := by
  have hn : (Real.exp (-y) : ℂ) ∈ K := by
    rw [Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_exp]
    exact inv_mem he
  have hp : (Real.exp y : ℂ) ∈ K := by rwa [Complex.ofReal_exp]
  have ht : (2 : ℂ) ∈ K := by simp
  have hc : (Real.cosh y : ℂ) ∈ K := by
    rw [Real.cosh_eq, Complex.ofReal_div, Complex.ofReal_add, show ((2 : ℝ) : ℂ) = 2 by norm_num]; exact div_mem (add_mem hp hn) ht
  have hs : (Real.sinh y : ℂ) ∈ K := by
    rw [Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_sub, show ((2 : ℝ) : ℂ) = 2 by norm_num]; exact div_mem (sub_mem hp hn) ht
  rw [h.2, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_gd, sin_gd, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_inv, Complex.ofReal_div]
  exact add_mem (inv_mem hc) (mul_mem (div_mem hs hc) hi)

end GudermannPairs
