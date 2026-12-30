import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A scalar two-dimensional copositivity test including the
degenerate endpoints. The variables b and c may both vanish. -/
noncomputable section
namespace Qutrit.Residual

def quadratic (P Q R b c : ℝ) := P*c^2+2*Q*b*c+R*b^2
def Safe (P Q R k : ℝ) : Prop :=
  P ≤ k ∧ R ≤ k ∧ (Q ≤ k ∨ (Q-k)^2 ≤ (k-P)*(k-R))

theorem sufficient {P Q R k : ℝ} (h : Safe P Q R k) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) : quadratic P Q R b c ≤ k*(b+c)^2 := by
  obtain ⟨hp,hr,hq⟩ := h
  unfold quadratic
  rcases le_or_gt Q k with hh|hh
  · linear_combination mul_le_mul_of_nonneg_right hp (sq_nonneg c) +
      mul_le_mul_of_nonneg_right hr (sq_nonneg b) +
      2*mul_le_mul_of_nonneg_right hh (mul_nonneg hb hc)
  have hs := hq.resolve_left hh.not_ge
  have hm : 0 < k-P := by
    have hpos := (sq_pos_of_pos (sub_pos.mpr hh)).trans_le hs
    exact pos_of_mul_pos_left hpos (sub_nonneg.mpr hr)
  apply le_of_mul_le_mul_left _ hm
  linear_combination mul_le_mul_of_nonneg_right hs (sq_nonneg b) +
    sq_nonneg ((k-P)*c-(Q-k)*b)

theorem safe_iff (P Q R k : ℝ) :
    Safe P Q R k ↔ ∀ b c, 0 ≤ b → 0 ≤ c → quadratic P Q R b c ≤ k*(b+c)^2 := by
  refine ⟨fun h _ _ => sufficient h,?_⟩
  intro h
  have hp : P ≤ k := by simpa [quadratic] using h 0 1 le_rfl zero_le_one
  have hr : R ≤ k := by simpa [quadratic] using h 1 0 zero_le_one le_rfl
  refine ⟨hp,hr,?_⟩
  rcases le_or_gt Q k with hh|hh
  · exact .inl hh
  right
  have hu := sub_pos.mpr hh
  rcases hp.eq_or_lt with he|he
  · subst P
    have h' := h (Q-k) (k-R+1) hu.le (by linarith)
    unfold quadratic at h'
    have ha := mul_pos (show 0 < k-R+2 by linarith) (sq_pos_of_pos hu)
    linarith only [ha,h']
  have hv := sub_pos.mpr he
  have h' := h (k-P) (Q-k) hv.le hu.le
  unfold quadratic at h'
  apply le_of_mul_le_mul_left _ hv
  linear_combination h'

theorem extended {P Q R k b c : ℝ} (h : Safe P Q R k) (hr : R ≤ Q)
    (hb : 0 ≤ b) (ht : 0 ≤ b+2*c) :
    quadratic P Q R b c ≤ k*(b+c)^2 := by
  rcases le_total 0 c with hc|hc
  · exact sufficient h hb hc
  have hh := mul_nonneg hb ht
  have hi := mul_nonpos_of_nonneg_of_nonpos hb hc
  unfold quadratic
  linear_combination mul_le_mul_of_nonneg_right h.1 (sq_nonneg c) +
    mul_le_mul_of_nonneg_right h.2.1 hh +
    2*mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) hi

#print axioms sufficient
#print axioms safe_iff
#print axioms extended
end Qutrit.Residual
