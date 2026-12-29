import Readout
import Mathlib.Tactic.FunProp

/-!
# A zero-mass rational stencil for the landing probabilities
Liuning Peng (Magicalliuning), with OpenAI Codex, GPT-6.
Source for the probability law and individual values: Alper Ferudun,
https://oeis.org/A402155/a402155.txt §3. The proof uses the integral directly.
-/

noncomputable section
namespace RotorMoment
open OMA.S_oeis_a402155 Real intervalIntegral

def root (x : ℝ) := √((2-cos x)^2-1)
def weight (x : ℝ) := 6 - 10*cos x^2 + 4*cos x^3
def field (x : ℝ) := sin x * root x ^ 3

lemma field_derivative (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) π) :
    HasDerivAt field (weight x * root x) x := by
  have c : cos x < 1 := by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl hx.2.le hx.1
  have p : 0 < (2-cos x)^2-1 := by nlinarith
  have dx : HasDerivAt (fun t : ℝ => (2-cos t)^2-1) (2*(2-cos x)*sin x) x := by
    convert ((((hasDerivAt_cos x).const_sub 2).pow 2).sub_const 1) using 1 <;> first | rfl | ring
  have dr : HasDerivAt root ((2*(2-cos x)*sin x)/(2*root x)) x :=
    dx.sqrt p.ne'
  have rpos : 0 < root x := sqrt_pos.mpr p
  have sq : root x ^ 2 = (2-cos x)^2-1 := sq_sqrt p.le
  have coeff : weight x = cos x * root x ^ 2 + 3*(2-cos x)*sin x^2 := by
    unfold weight
    rw [sq]
    linear_combination (-3*(2-cos x)) * sin_sq_add_cos_sq x
  unfold field
  convert ((hasDerivAt_sin x).mul (dr.pow 3)) using 1 <;> try rfl
  rw [coeff]
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem radical_cancels : (∫ x in (0:ℝ)..π, weight x * root x) = 0 := by
  have cf : Continuous field := by unfold field root; fun_prop
  have cw : Continuous (fun x => weight x * root x) := by unfold weight root; fun_prop
  have h := integral_eq_sub_of_hasDerivAt_of_le pi_pos.le cf.continuousOn
    field_derivative (cw.intervalIntegrable _ _)
  simpa [field] using h

lemma polynomial_part : (∫ x in (0:ℝ)..π, weight x * (2-cos x)) = π/2 := by
  have h3 : (∫ x in (0:ℝ)..π, cos x^3) = 0 := by
    rw [show (3:ℕ)=1+2 by rfl,integral_cos_pow]
    simp [integral_cos]
  have h4 : (∫ x in (0:ℝ)..π, cos x^4) = 3/8 * π := by
    have h := integral_cos_pow (a:=0) (b:=π) 2
    norm_num [integral_cos_sq] at h
    linarith
  have eqn : (fun x => weight x * (2-cos x)) =
      fun x : ℝ => 12 - 6*cos x - 20*cos x^2 + 18*cos x^3 - 4*cos x^4 := by
    funext x; unfold weight; ring
  rw [eqn,integral_sub,integral_add,integral_sub,integral_sub,
    integral_const,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    h4,h3,integral_cos_sq,integral_cos]
  · simp; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

def mode (i : ℤ) (t : ℝ) := (2-cos t-root t)*cos (i*t)
lemma mode_int (i : ℤ) : IntervalIntegrable (mode i) MeasureTheory.volume 0 π := by
  apply Continuous.intervalIntegrable
  unfold mode root
  fun_prop

theorem identity : 2*q 0 + 6*q 1 - 10*q 2 + 2*q 3 = 1 := by
  have core : (∫ x in (0:ℝ)..π, mode 0 x + 3*mode 1 x - 5*mode 2 x + mode 3 x) = π/2 := by
    have eqn : (fun x => mode 0 x + 3*mode 1 x - 5*mode 2 x + mode 3 x) =
        fun x => weight x * (2 - cos x) - weight x * root x := by
      funext t
      norm_num [weight,mode,cos_three_mul,cos_two_mul]
      ring
    rw [eqn,integral_sub,polynomial_part,radical_cancels,sub_zero]
    all_goals apply Continuous.intervalIntegrable; simp only [weight, root]; fun_prop
  rw [integral_add,integral_sub,integral_add,integral_const_mul,integral_const_mul] at core
  · have repr (j : ℤ) : q j = (1/π) * ∫ x in (0:ℝ)..π, mode j x := rfl
    rw [repr,repr,repr,repr]
    field_simp
    linarith
  all_goals apply Continuous.intervalIntegrable; unfold mode root; fun_prop

end RotorMoment
end
#print axioms RotorMoment.identity
