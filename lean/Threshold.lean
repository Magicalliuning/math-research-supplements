import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

open scoped Real
namespace Wave
noncomputable section

def t4 : ℝ := (1 + √17) / 4
def cubic (t : ℝ) : ℝ := t^3 + 2*t^2 - 4*t - 4

theorem root5_exists : ∃ t : ℝ, t ∈ Set.Icc (170927535943692283922/10^20) (170927535943692283923/10^20) ∧ cubic t = 0 := by
  have h : Continuous cubic := by unfold cubic; fun_prop
  apply intermediate_value_Icc (by norm_num) h.continuousOn
  norm_num [Set.mem_Icc,cubic]

def t5 : ℝ := root5_exists.choose
theorem t5_zero : cubic t5 = 0 := root5_exists.choose_spec.2

theorem t5_bracket : 170927535943692283922/10^20 ≤ t5 ∧ t5 ≤ 170927535943692283923/10^20 :=
  root5_exists.choose_spec.1

theorem t4_bracket : 128077640640441513745/10^20 < t4 ∧ t4 < 128077640640441513746/10^20 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have s := Real.sqrt_nonneg (17:ℝ)
  unfold t4
  constructor
  · have : (412310562561766054980:ℝ)/10^20 < √17 :=
      (sq_lt_sq₀ (by norm_num) s).mp (by rw [h]; norm_num)
    linarith
  · have : √17 < (412310562561766054984:ℝ)/10^20 :=
      (sq_lt_sq₀ s (by norm_num)).mp (by rw [h]; norm_num)
    linarith

theorem t4_pos : 1 < t4 := by linarith [t4_bracket.1]
theorem t5_pos : 1 < t5 := by linarith [t5_bracket.1]
theorem t4_zero : 2*t4^2-t4-2 = 0 := by
  unfold t4
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17) / 8

theorem bound4 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 2+t-2*t^2 ↔ t ≤ t4 := by
  have e : 2+t-2*t^2 = (t4-t)*(2*(t4+t)-1) := by linear_combination -t4_zero
  rw [e, mul_nonneg_iff_of_pos_right (by linarith [t4_pos] : 0 < 2*(t4+t)-1), sub_nonneg]

theorem bound5 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 4+4*t-2*t^2-t^3 ↔ t ≤ t5 := by
  let g := t^2+t*t5+t5^2+2*(t+t5)-4
  have h := t5_bracket.1
  have gpos : 0 < g := by
    have hl : 3/2 < t5 := by linarith
    unfold g
    nlinarith [mul_nonneg ht (show 0 ≤ t5 by linarith)]
  have e : 4+4*t-2*t^2-t^3 = (t5-t)*g := by
    have he := t5_zero
    unfold cubic at he
    unfold g
    linear_combination -he
  rw [e, mul_nonneg_iff_of_pos_right gpos, sub_nonneg]

theorem root5_unique {r : ℝ} (hr : 0 < r) (he : cubic r = 0) : r = t5 := by
  have h : (t5-r)*(r^2+r*t5+t5^2+2*(r+t5)-4) = 0 := by
    have e := t5_zero
    unfold cubic at he e
    linear_combination e - he
  have hl : 3/2 < t5 := by linarith [t5_bracket.1]
  have hp : 0 < r^2+r*t5+t5^2+2*(r+t5)-4 := by
    nlinarith [mul_nonneg hr.le (show 0 ≤ t5 by linarith)]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')).symm

theorem pure4 {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ t4) (x y z : ℝ) :
    t * (x^2 + y^2 + x*y + x*z + y*z) ≤ (1+t)*(x^2+y^2+z^2) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(1+t))
  have h := mul_nonneg ((bound4 ht).mpr hl) (sq_nonneg (x+y))
  have d := mul_nonneg (by positivity : 0 ≤ (1+t)*(2+t)) (sq_nonneg (x-y))
  linarith only [h,d,sq_nonneg (2*(1+t)*z-t*(x+y))]

theorem pure5 {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ t5) (x y z : ℝ) :
    t * (x^2 + y^2 + x*y + x*z) ≤ (1+t)*(x^2+y^2+z^2) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(1+t))
  have h := mul_nonneg ((bound5 ht).mpr hl) (sq_nonneg x)
  have d := mul_nonneg (by positivity : 0 ≤ 1+t) (sq_nonneg (2*y-t*x))
  linarith only [h,d,sq_nonneg (2*(1+t)*z-t*x)]

theorem pure6 {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 2) (x y z : ℝ) :
    t * (x^2 + x*y + max (y^2) (x*z)) ≤ (1+t)*(x^2+y^2+z^2) := by
  have u : 2*(x^2 + x*y + max (y^2) (x*z)) ≤ 3*(x^2+y^2+z^2) := by
    rcases le_total (y^2) (x*z) with h|h
    · rw [max_eq_right h]
      linarith only [sq_nonneg (x-y-z),sq_nonneg (y-z),sq_nonneg y,sq_nonneg z]
    · rw [max_eq_left h]
      linarith only [sq_nonneg (x-y),sq_nonneg z]
  linarith only [mul_le_mul_of_nonneg_left u ht,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ x^2+y^2+z^2 by positivity)]

theorem improvements : 1253/1000 < t4 ∧ 147/100 < t5 ∧ (241/125:ℝ) < 2 := by
  obtain ⟨h,_⟩ := t4_bracket
  obtain ⟨g,_⟩ := t5_bracket
  exact ⟨by linarith, by linarith, by norm_num⟩
end
end Wave
#print axioms Wave.root5_unique
#print axioms Wave.pure4
#print axioms Wave.pure5
#print axioms Wave.pure6
#print axioms Wave.improvements

