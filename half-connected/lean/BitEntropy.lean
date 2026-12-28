import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A Bernoulli entropy loss, in unnormalised counts. All the inequalities
include zero-size branches and use the convention 0 log 0 = 0. -/
noncomputable section
open Real
namespace BitEntropy

def potential (k : ℕ) (a : ℝ) := a * ((k:ℝ) * log 2 - log a)
def gain (x y : ℝ) := (x+y)*log 2 + x*log x + y*log y - (x+y)*log (x+y)
def theta (j : ℕ) : ℝ := (2^j-1) * (log (2^j) - log (2^j-1))

theorem split (k : ℕ) (x y : ℝ) :
    potential (k+1) (x+y) = potential k x + potential k y + gain x y := by
  unfold potential gain
  push_cast
  ring

private lemma tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x * log a ≤ x * log x + a - x := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [ha.le]
  have h := log_le_sub_one_of_pos (div_pos ha hx)
  rw [log_div ha.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at h'
  linarith

lemma compare {x y w z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 < w) (hz : 0 < z) :
    (x+y)*log 2 + x*log w + y*log z - (x+y)*log (w+z) ≤ gain x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx',hy',gain]
  have hsum := add_pos hw hz
  have h1 := mul_pos h hw
  have h2 := mul_pos h hz
  have ha := tangent hx (div_pos h1 hsum)
  have hb := tangent hy (div_pos h2 hsum)
  rw [log_div h1.ne' hsum.ne',log_mul h.ne' hw.ne'] at ha
  rw [log_div h2.ne' hsum.ne',log_mul h.ne' hz.ne'] at hb
  have he : (x+y)*w/(w+z)+(x+y)*z/(w+z) = x+y := by
    rw [← add_div, ← mul_add,mul_div_cancel_right₀ _ hsum.ne']
  unfold gain
  linarith only [ha,hb,he]

theorem gain_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ gain x y := by
  have h := compare hx hy zero_lt_one zero_lt_one
  norm_num at h
  linarith

theorem theta_step (j : ℕ) : theta (j+1) - theta j = gain (2^j-1) (2^j) := by
  unfold theta gain
  rw [pow_succ, log_mul (by positivity) (by norm_num),
    show (2:ℝ)^j-1+2^j=2^j*2-1 by ring]
  ring

@[simp] theorem theta_zero : theta 0 = 0 := by simp [theta]
@[simp] theorem theta_one : theta 1 = log 2 := by norm_num [theta]

theorem increasing : Monotone theta := by
  apply monotone_nat_of_le_succ
  intro j
  rw [← sub_nonneg,theta_step]
  exact gain_pos (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)

private lemma sign {w z : ℝ} (hw : 0 < w) (hz : 0 < z) :
    2*log 2+log w+log z-2*log (w+z) ≤ 0 := by
  have h : (2:ℝ)^2 * w * z ≤ (w+z)^2 := by nlinarith [sq_nonneg (w-z)]
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) hz.ne',log_mul (by norm_num) hw.ne',
    log_pow,log_pow] at he
  norm_num at he
  linarith

/-- If the pivotal bias is at least 1/(2^(j+1)-1), this bit pays
the increment in weight of a cut with j+1 as-yet unrevealed edges. -/
theorem allocate (j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : x+y ≤ ((2:ℝ)^(j+1)-1)*(y-x)) :
    (theta (j+1)-theta j)*(y-x) ≤ gain x y := by
  rw [theta_step]
  by_cases hj : j = 0
  · subst j
    norm_num at hh
    have he : x = 0 := by linarith
    simp [he,gain,mul_comm]
  have hw : 0 < (2:ℝ)^j - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hj)
  have hz : 0 < (2:ℝ)^j := by positivity
  have hl : x ≤ (2^j-1)*(y-x) := by rw [pow_succ] at hh; linarith
  apply le_trans _ (compare hx hy hw hz)
  have he := mul_le_mul_of_nonpos_left hl (sign hw hz)
  unfold gain
  linarith only [he]

#print axioms allocate
#print axioms increasing
end BitEntropy
