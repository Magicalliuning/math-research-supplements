import AreaMonomial

/-! Quantitative midpoint bounds for the real norm and complex monomials.
The parameters t and u need not be equal. -/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace AreaChart
namespace Disc

def mix (t u : ℝ) (x y : ℂ) : ℂ := t • x + u • y

def variance (t u : ℝ) (x y : ℂ) : ℝ := t*u*‖x-y‖^2

def pairs (n : ℕ) : ℝ := n * ((n:ℝ)-1)/2

variable {t u : ℝ} {x y : ℂ}

lemma var_nonneg (ht : 0 ≤ t) (hu : 0 ≤ u) (x y : ℂ) :
    0 ≤ variance t u x y := by unfold variance; positivity

lemma variance_eq (htu : t+u=1) (x y : ℂ) :
    ‖mix t u x y‖^2 + variance t u x y = t*‖x‖^2 + u*‖y‖^2 := by
  have he : u = 1-t := by linarith
  rw [he]
  simp only [mix,variance,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.real_smul_re,Complex.real_smul_im]
  ring

lemma variance_le (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t+u=1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖mix t u x y‖^2 + variance t u x y ≤ 1 := by
  rw [variance_eq htu]
  have hx' : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy' : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left hx' ht,mul_le_mul_of_nonneg_left hy' hu]

lemma mix_le (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t+u=1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖mix t u x y‖ ≤ 1 := by
  nlinarith [variance_le ht hu htu hx hy,var_nonneg ht hu x y]

lemma power_le (n : ℕ) (hx : ‖x‖ ≤ 1) : ‖x^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

lemma diff_power (n : ℕ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x^n-y^n‖ ≤ n*‖x-y‖ := by
  cases n with
  | zero => simp
  | succ k => simpa using powers k (by norm_num : (0:ℝ) ≤ 1) hx hy

lemma step (n : ℕ) (htu : t+u=1) (x y : ℂ) :
    mix t u (x^(n+1)) (y^(n+1)) - (mix t u x y)^(n+1) =
      mix t u x y * (mix t u (x^n) (y^n) - (mix t u x y)^n) +
      (t*u) • ((x-y)*(x^n-y^n)) := by
  have he : u = 1-t := by linarith
  rw [he]
  simp only [mix,Complex.real_smul, Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    pow_succ]
  ring

theorem power_error (n : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t+u=1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖mix t u (x^n) (y^n) - (mix t u x y)^n‖ ≤ pairs n * variance t u x y := by
  induction n with
  | zero => simp [pairs,mix,←add_smul,htu]
  | succ n ih =>
    rw [step n htu]
    apply le_trans (norm_add_le _ _)
    have h₁ := norm_nonneg (mix t u (x^n) (y^n) - (mix t u x y)^n)
    rw [norm_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht hu),norm_mul]
    calc
      _ ≤ (1:ℝ) * (pairs n * variance t u x y) +
          t*u*(‖x-y‖ * (n*‖x-y‖)) :=
        add_le_add (mul_le_mul (mix_le ht hu htu hx hy) ih h₁ zero_le_one)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (diff_power n hx hy)
            (norm_nonneg _)) (mul_nonneg ht hu))
      _ = _ := by simp only [variance,pairs,Nat.cast_succ]; ring

#print axioms variance_eq
#print axioms power_error
end Disc
end AreaChart
