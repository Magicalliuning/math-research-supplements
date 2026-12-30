import Mathlib
import WorkCheck

-- Credit: @kamn, integration argument from PR 188176.
-- Source: https://github.com/kamn/open-math-agents/blob/58691f0e066bffccc8d7a36db3dd319459a48da6/proofs/oeis-a402155.R1.H4.R1.H1.lean
-- Reused from TripleTransfer.lean.in with the declaration of err omitted.
-- Apache-2.0. Assembly by Liuning Peng with OpenAI Codex.
namespace RotorTwoSites
open OMA.S_oeis_a402155 Real intervalIntegral Set

lemma weighted_arc : (∫ u in (0:ℝ)..1, u^2 * √(2-u^2)) = π/8 := by
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : √2 * sin (π/4) = 1 := by rw [sin_pi_div_four]; nlinarith
  have h := integral_comp_mul_deriv (a := (0:ℝ)) (b := π/4)
    (f := fun t : ℝ => √2 * sin t) (f' := fun t : ℝ => √2 * cos t)
    (g := fun u : ℝ => u^2 * √(2-u^2)) (fun t _ => (hasDerivAt_sin t).const_mul _)
    (by fun_prop) (by fun_prop)
  simp only [sin_zero,mul_zero,he] at h
  rw [← h]
  calc
    _ = ∫ t in (0:ℝ)..π/4, 4 * (sin t ^ 2 * cos t ^ 2) := by
      apply integral_congr; intro t ht
      rw [uIcc_of_le (by positivity : 0 ≤ π/4)] at ht
      have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
      have rad : 2-(√2*sin t)^2 = (√2*cos t)^2 := by
        rw [mul_pow,mul_pow,hs]; nlinarith [sin_sq_add_cos_sq t]
      simp only [Function.comp_apply,rad,sqrt_sq (mul_nonneg (sqrt_nonneg _) hc)]
      rw [mul_pow,hs]
      nlinarith [show (√2 * cos t)^2 = 2*cos t^2 by rw [mul_pow,hs],
        show (√2)^2*(sin t)^2*(cos t)^2 = 2*(sin t)^2*(cos t)^2 by rw [hs]]
    _ = _ := by rw [integral_const_mul,integral_sin_sq_mul_cos_sq,show 4*(π/4)=π by ring]; simp; ring

lemma weighted_radical : (∫ t in (0:ℝ)..π, (1+cos t)*√((2-cos t)^2-1)) = π := by
  have subst := integral_comp_mul_deriv (a := (0:ℝ)) (b := π)
    (f := fun t : ℝ => cos (t/2)) (f' := fun t => -(sin (t/2))/2)
    (g := fun u : ℝ => u^2 * √(2-u^2)) (fun t _ => by
      convert ((hasDerivAt_id t).div_const 2).cos using 1 <;> simp <;> ring)
    (by fun_prop) (by fun_prop)
  simp only [zero_div,cos_zero,cos_pi_div_two] at subst
  rw [integral_symm (a := (0:ℝ)) (b := 1),weighted_arc] at subst
  calc
    _ = ∫ t in (0:ℝ)..π, (-8) * ((cos (t/2)^2 * √(2-cos (t/2)^2)) * (-(sin (t/2))/2)) := by
      apply integral_congr; intro t ht
      rw [uIcc_of_le pi_pos.le] at ht
      have hs := sin_nonneg_of_mem_Icc (x := t/2) ⟨by linarith [ht.1],by linarith [ht.2,pi_pos]⟩
      have hd := cos_two_mul (t/2)
      rw [show 2*(t/2)=t by ring] at hd
      have half : cos t = 1-2*sin (t/2)^2 := by nlinarith [sin_sq_add_cos_sq (t/2)]
      have rad : (2-cos t)^2-1 = (2*sin (t/2))^2 * (2-cos (t/2)^2) := by
        rw [half,show 2-cos (t/2)^2=1+sin (t/2)^2 by linarith [sin_sq_add_cos_sq (t/2)]]
        ring
      dsimp only
      rw [rad,sqrt_mul (by positivity),sqrt_sq (by positivity),hd]
      ring
    _ = _ := by rw [integral_const_mul]; simp only [Function.comp_apply] at subst; linarith

theorem pair_probability : q 0 + q 1 = 1/2 := by
  simp only [q,Int.cast_zero,zero_mul,cos_zero,mul_one,Int.cast_one,one_mul,← mul_add]
  rw [← integral_add]
  · have eqn : (fun t : ℝ => (2 - cos t - √((2 - cos t)^2 - 1)) +
        (2 - cos t - √((2 - cos t)^2 - 1)) * cos t) =
      fun t : ℝ => ((2 + cos t) - cos t^2) - (1+cos t)*√((2-cos t)^2-1) := by
        funext; ring
    rw [eqn,integral_sub,integral_sub,integral_add,integral_cos_sq,integral_cos,integral_const,weighted_radical]
    · simp; field_simp [pi_ne_zero]; ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  all_goals apply Continuous.intervalIntegrable; fun_prop

end RotorTwoSites
#print axioms RotorTwoSites.pair_probability
