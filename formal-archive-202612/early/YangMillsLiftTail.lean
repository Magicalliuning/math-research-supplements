import Mathlib.Tactic

namespace YangMillsLiftTail
open Filter
open scoped Topology BigOperators
noncomputable section

theorem rarity_budget (β logCap : ℝ) (h : 4*logCap ≤ (19/100:ℝ)*β) :
    Real.exp (β*(48*(1/20:ℝ)^2-1/2)+4*logCap) ≤ Real.exp (-(19/100:ℝ)*β) := by
  apply Real.exp_le_exp.mpr; linarith

theorem animal_budget {β : ℝ}
    (h : Real.log 800 ≤ β*((19/100:ℝ)/24-1/300)) (hb : 0 ≤ β) :
    400*Real.exp (-β/4) ≤ Real.exp (-β/300) ∧
    800*Real.exp (-(19/100:ℝ)*β/24) ≤ Real.exp (-β/300) := by
  have ln : Real.log 400 ≤ Real.log 800 := Real.log_le_log (by norm_num) (by norm_num)
  constructor
  · calc
      _ = Real.exp (Real.log 400 - β/4) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<400)]; congr 2; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · calc
      _ = Real.exp (Real.log 800 - (19/100:ℝ)*β/24) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<800)]; congr 2; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem tail_sum (b : ℝ) (R : ℕ) (hb : 0 ≤ b) (hl : b < 1) :
    ∑' k : ℕ, b^(R+k) = b^R / (1-b) := by
  simp_rw [pow_add]
  rw [tsum_mul_left,tsum_geometric_of_lt_one hb hl,div_eq_mul_inv]

/-- Fixed physical word and fixed error order need only a fixed stencil. -/
theorem fixed_buffer (a s p : ℝ) (hs : 0<s) : ∃ R : ℕ, ∀ (x β : ℝ),
    0 ≤ x → s*x/2 ≤ β →
    Real.exp (a*x - β*(R:ℝ)/300) ≤ Real.exp (-p*x) := by
  obtain ⟨R,hr⟩ := exists_nat_ge (600*(a+p)/s)
  refine ⟨R, fun x β hx hb => Real.exp_le_exp.mpr ?_⟩
  have budget := (div_le_iff₀ hs).mp hr
  nlinarith [mul_le_mul_of_nonneg_right budget hx,
    mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ R by positivity)]

end
end YangMillsLiftTail
