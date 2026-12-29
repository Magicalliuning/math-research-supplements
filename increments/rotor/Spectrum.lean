import Moment

/-!
# Odd Chebyshev modes in the A402155 integral
Liuning Peng (Magicalliuning), with OpenAI Codex (GPT-6).
The probability kernel and the first substitution are from Alper Ferudun
https://oeis.org/A402155/a402155.txt §3.2. The half-angle manipulation
also follows the weighted_radical argument of @kamn in PR 188176.
-/

noncomputable section
namespace RotorSpectrum
open OMA.S_oeis_a402155 Real intervalIntegral RotorMoment

/-- Qₖ(x) = 2^(k+1) Tₖ((1-x)/2), via its division-free recurrence. -/
def Q : ℕ → ℝ → ℝ
  | 0, _ => 2
  | 1, x => 2*(1-x)
  | k+2, x => 2*(1-x)*Q (k+1) x - 4*Q k x

lemma continuousQ (k : ℕ) : Continuous (Q k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [show Q 0 = fun _ => 2 by rfl]; fun_prop
  | one => simp only [show Q 1 = fun x => 2*(1-x) by rfl]; fun_prop
  | more k ih jh =>
    rw [show Q (k+2) = fun x => 2*(1-x)*Q (k+1) x - 4*Q k x by rfl]
    fun_prop

lemma cos_rel (x y : ℝ) : cos (x+y) + cos (x-y) = 2*cos x*cos y := by
  rw [cos_add,cos_sub]
  ring

theorem evalQ (k : ℕ) (t : ℝ) : Q k (1-2*cos t) = 2^(k+1) * cos (k*t) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [Q]
  | one => norm_num [Q]; ring
  | more k ih jh =>
    rw [Q,jh,ih]
    have h := cos_rel (((k:ℝ)+1)*t) t
    rw [show ((k:ℝ)+1)*t+t=(k+2:ℝ)*t by ring,show ((k:ℝ)+1)*t-t=k*t by ring] at h
    push_cast
    rw [pow_succ _ (k+2), pow_succ _ (k+1)]
    linear_combination -(2:ℝ)^(k+1)*4*h

lemma half_angle (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..π, f (cos t) * root t) =
    4 * ∫ u in (0:ℝ)..1, f (2*u^2-1) * √(2-u^2) := by
  have subst := integral_comp_mul_deriv (a := (0:ℝ)) (b := π)
    (f := fun t : ℝ => cos (t/2)) (f' := fun t => -(sin (t/2))/2)
    (g := fun u : ℝ => f (2*u^2-1) * √(2-u^2)) (fun t _ => by
      convert ((hasDerivAt_id t).div_const 2).cos using 1 <;> first | rfl | (simp; ring))
    (by fun_prop) (by fun_prop)
  simp only [zero_div,cos_zero,cos_pi_div_two,Function.comp_apply] at subst
  rw [integral_symm (a := (0:ℝ)) (b := 1)] at subst
  calc
    _ = ∫ t in (0:ℝ)..π, (-4) * ((f (2*cos (t/2)^2-1)*√(2-cos (t/2)^2)) * (-(sin (t/2))/2)) := by
      apply integral_congr; intro t ht
      rw [Set.uIcc_of_le pi_pos.le] at ht
      have hs := sin_nonneg_of_mem_Icc (x := t/2) ⟨by linarith [ht.1],by linarith [ht.2,pi_pos]⟩
      have hd := cos_two_mul (t/2)
      rw [show 2*(t/2)=t by ring] at hd
      have ht2 : cos t = 1-2*sin (t/2)^2 := by nlinarith [sin_sq_add_cos_sq (t/2)]
      have rad : (2-cos t)^2-1 = (2*sin (t/2))^2 * (2-cos (t/2)^2) := by
        rw [ht2,show 2-cos (t/2)^2=1+sin (t/2)^2 by linarith [sin_sq_add_cos_sq (t/2)]]
        ring
      dsimp only
      unfold root
      rw [rad,sqrt_mul (by positivity),sqrt_sq (by positivity),hd]
      ring
    _ = _ := by rw [integral_const_mul]; linarith

lemma quarter_angle (k : ℕ) :
    (∫ u in (0:ℝ)..1, Q k (2*u^2-1) * √(2-u^2)) =
    2^(k+1) * ∫ t in (0:ℝ)..π/4, (1+cos (2*t))*cos ((2*k:ℝ)*t) := by
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : √2 * sin (π/4) = 1 := by rw [sin_pi_div_four]; nlinarith
  have hc := continuousQ k
  have h := integral_comp_mul_deriv (a := (0:ℝ)) (b := π/4)
    (f := fun t : ℝ => √2 * sin t) (f' := fun t : ℝ => √2 * cos t)
    (g := fun u : ℝ => Q k (2*u^2-1) * √(2-u^2)) (fun t _ => (hasDerivAt_sin t).const_mul _)
    (by fun_prop) (by fun_prop)
  simp only [sin_zero,mul_zero,he,Function.comp_apply] at h
  rw [← h,← integral_const_mul]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by positivity : 0 ≤ π/4)] at ht
  have hc' := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
  have rad : 2-(√2*sin t)^2 = (√2*cos t)^2 := by
    rw [mul_pow,mul_pow,hs]; nlinarith [sin_sq_add_cos_sq t]
  have ev : 2*(√2*sin t)^2-1 = 1-2*cos (2*t) := by
    rw [mul_pow,hs,cos_two_mul]; nlinarith [sin_sq_add_cos_sq t]
  dsimp only
  rw [rad,sqrt_sq (by positivity),ev,evalQ,show (2*k:ℝ)*t=k*(2*t) by ring]
  rw [mul_assoc (2^(k+1) * _),← sq,mul_pow,hs,cos_two_mul]
  ring

def unitArc (k : ℕ) := ∫ t in (0:ℝ)..π/4, cos ((2*k:ℝ)*t)

lemma zeroArc : unitArc 0 = π/4 := by simp [unitArc]

lemma arc_eval (k : ℕ) (h : 0 < k) :
    unitArc k = sin (k*π/2) / (2*k) := by
  unfold unitArc
  rw [integral_comp_mul_left cos (by positivity : (2*k:ℝ) ≠ 0), integral_cos,
      show 2*(k:ℝ)*(π/4) = k*π/2 by ring,mul_zero,sin_zero,sub_zero,smul_eq_mul]
  ring

lemma evenArc (k : ℕ) (h : 0 < k) : unitArc (2*k) = 0 := by
  rw [arc_eval _ (by omega)]
  push_cast
  rw [show 2*(k:ℝ)*π/2=k*π by ring,sin_nat_mul_pi,zero_div]

lemma oddArc (k : ℕ) : unitArc (2*k+1) = (-1)^k/(2*(2*(k:ℝ)+1)) := by
  rw [arc_eval _ (by omega)]
  push_cast
  rw [show (2*(k:ℝ)+1)*π/2=π/2+k*π by ring, sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

lemma cos_mixed (k : ℕ) :
    (∫ t in (0:ℝ)..π/4, (1+cos (2*t))*cos ((2*(k+1:ℕ):ℝ)*t)) =
      unitArc (k+1) + (unitArc (k+2)+unitArc k)/2 := by
  have e : (fun t : ℝ => (1+cos (2*t))*cos ((2*(k+1:ℕ):ℝ)*t)) =
      fun t => cos ((2*(k+1:ℕ):ℝ)*t) +
        (cos ((2*(k+2:ℕ):ℝ)*t)+cos ((2*k:ℝ)*t))/2 := by
    funext t
    have h := cos_rel ((2*(k+1:ℕ):ℝ)*t) (2*t)
    push_cast at h ⊢
    rw [show (2*((k:ℝ)+1))*t+2*t=2*(k+2:ℝ)*t by ring,
        show (2*((k:ℝ)+1))*t-2*t=2*(k:ℝ)*t by ring] at h
    linarith
  unfold unitArc
  rw [e, integral_add, integral_div, integral_add]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem odd_moment (k : ℕ) (h : 0 < k) :
    ((2*k:ℝ)+1) * (∫ t in (0:ℝ)..π, Q (2*k+1) (cos t) * root t) =
      2^(2*k+1+2) * (-1)^k := by
  rw [half_angle _ (continuousQ _),quarter_angle,cos_mixed,oddArc,evenArc _ h,
    show 2*k+2=2*(k+1) by omega,evenArc (k+1) (by omega)]
  rw [add_zero,zero_div,add_zero,pow_succ _ (2*k+1+1)]
  field_simp
  ring

theorem first_moment :
    (∫ t in (0:ℝ)..π, Q 1 (cos t) * root t) = 8 + 2*π := by
  rw [half_angle _ (continuousQ _),quarter_angle,cos_mixed 0,zeroArc,
    show 0+2=2*1 by decide,evenArc 1 (by decide),show 0+1=2*0+1 by decide,oddArc]
  norm_num
  ring
end RotorSpectrum
end
#print axioms RotorSpectrum.odd_moment
#print axioms RotorSpectrum.first_moment
