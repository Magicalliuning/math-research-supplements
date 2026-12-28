import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CommonPoint
def W (x : ℝ) := 6*x^2+8*x^3+3*x^4

-- A prefix of the negative moment is recovered exactly on every long ray.
theorem cancel (t : ℝ) :
    6*t^2*(t/3)^2+8*t*(t/3)^3+3*(t/3)^4 = t^4 := by ring

theorem short (t m M : ℝ) (ht : 0 < t) (h : t < 1)
    (hm : 0 ≤ m) (hM : m < M) :
    W (t/3)*(M^2-m^2) < M^2-t^2*m^2 := by
  have hp : 0 < M^2-m^2 := by nlinarith
  have hw : W (t/3) < 1 := by
    have hh : t^2 < 1 := by nlinarith
    have h3 : t^3 < 1 := by nlinarith [mul_lt_mul_of_pos_right hh ht]
    have h4 : t^4 < 1 := by nlinarith [mul_lt_mul_of_pos_right h3 ht]
    unfold W
    linarith
  linarith [mul_lt_mul_of_pos_right hw hp,
    mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith) (sq_nonneg m)]

-- Along p + s v the affine score is a - b*s.
theorem clipped (a b m M r : ℝ) (ha : 0 < a) (hM : 0 < M)
    (hm : 0 ≤ m) (hi : a-b*m ≤ r) (ho : 0 ≤ a-b*M) :
    min 1 (max 0 (1-r/a)) ≤ m/M := by
  apply le_trans (min_le_right _ _)
  refine max_le (div_nonneg hm hM.le) ?_
  rw [show 1-r/a = (a-r)/a by field_simp]
  exact (div_le_div_iff₀ ha hM).mpr (by
    linarith [mul_le_mul_of_nonneg_right hi hM.le,
      mul_le_mul_of_nonneg_right ho hm])

theorem strictRay (M w g m t : ℝ) (hM : 0 < M) (hf : w-1 < g) :
    M^2*(w-g)-t^2*m^2 < M^2-t^2*m^2 := by
  linarith [mul_lt_mul_of_pos_left (show w-g < 1 by linarith) (pow_pos hM 2)]

theorem payment (u v a b d : ℝ) (ha : 0 < a) (hd : 0 < d) (h : u ≤ v)
    (hb : a ≤ b) : a*((u-v+d)/d) ≤ b := by
  apply le_trans _ hb
  have h1 : (u-v+d)/d ≤ 1 := (div_le_one hd).mpr (by linarith)
  exact mul_le_of_le_one_right ha.le h1

theorem contraction (B v p c r : ℝ) (hB : 1 < B) (hv : v < 1)
    (hpc : c < p) 
    (h : (B-v)*((p-r)/(p-c))^2 ≤ B-1) :
    (1-Real.sqrt ((B-1)/(B-v)))*p + Real.sqrt ((B-1)/(B-v))*c ≤ r := by
  have hpos : 0 < B-v := by linarith
  have hu : (p-r)/(p-c) ≤ Real.sqrt ((B-1)/(B-v)) := by
    apply Real.le_sqrt_of_sq_le
    exact (le_div_iff₀ hpos).mpr (by linarith)
  linarith [(div_le_iff₀ (sub_pos.mpr hpc)).mp hu]


theorem triple : (75/101:ℝ)^2*(W (2/5)-W (1/4)) > W (2/5)-1 ∧
    ( (2/7-1/5)/(2/7+3) : ℝ) = 3/115 ∧
    ( (3/115)+(1-3/115)*(11/50) : ℝ) < 1/4 ∧
    (-(1/2) * (1/50) : ℝ) = -(1/100) := by
  norm_num [W]
#print axioms triple
#print axioms cancel
#print axioms short
#print axioms clipped
#print axioms strictRay
#print axioms payment
#print axioms contraction
end CommonPoint
