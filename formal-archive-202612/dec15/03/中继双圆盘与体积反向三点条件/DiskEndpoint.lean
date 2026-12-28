import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace DiskEndpoint

def cost (a b d t : ℝ) : ℝ := t*a^2+(1-t)*b^2-t*(1-t)*d^2
noncomputable def pick (a b d : ℝ) : ℝ := (d^2+b^2-a^2)/(2*d^2)

theorem overlap (a b d t : ℝ) (hd : 0 ≤ d) (h : d ≤ a+b)
    (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ cost a b d t := by
  rw [show cost a b d t = (t*a-(1-t)*b)^2+t*(1-t)*((a+b)^2-d^2) by
    unfold cost; ring]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (sub_nonneg.mpr (pow_le_pow_left₀ hd h 2)))

theorem separate (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b < d) :
    0 < pick a b d ∧ pick a b d < 1 ∧ cost a b d (pick a b d) < 0 := by
  have hd : 0 < d := by linarith
  have hd2 : 0 < d^2 := pow_pos hd 2
  have h1 : 0 < d^2-(a+b)^2 := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < d+(a+b) by linarith)]
  have h2 : 0 < d^2-(a-b)^2 := by nlinarith [mul_nonneg ha hb]
  have den : 0 < 2*d^2 := by linarith
  refine ⟨div_pos (by nlinarith [mul_nonneg ha hb]) den,
    (div_lt_one den).mpr (by nlinarith [mul_nonneg ha hb]), ?_⟩
  have e : 4*d^2*cost a b d (pick a b d) =
      -(d^2-(a+b)^2)*(d^2-(a-b)^2) := by
    unfold cost pick
    field_simp
    ring
  have hn := mul_neg_of_neg_of_pos (neg_lt_zero.mpr h1) h2
  by_contra! bad
  exact (not_lt_of_ge (mul_nonneg (show 0 ≤ 4*d^2 by linarith) bad)) (e.symm ▸ hn)

theorem regression :
    cost 0 1 2 1 = 0 ∧ cost 0 1 2 (pick 0 1 2) = -9/16 ∧
    cost 1 0 2 (pick 1 0 2) = -9/16 ∧ cost 0 0 2 (pick 0 0 2) = -1 ∧
    cost 1 2 3 (2/3) = 0 ∧ cost 0 0 0 (1/2) = 0 := by
  norm_num [cost,pick]

#print axioms overlap
#print axioms separate
#print axioms regression
end DiskEndpoint
