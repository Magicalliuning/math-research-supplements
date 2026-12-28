import Mathlib

namespace YangMillsPlaquetteHop
open Filter
open scoped Topology
noncomputable section

def overlapVariance (a b : ℝ) (h : ℕ) := (1+3*b^h)/4 - a^(2*h)
def hop (a b : ℝ) := (a^2/(1-a^2) + 3*(a^2*b)/(1-a^2*b) - 4*a^4/(1-a^4))/64

private theorem geometric_one (x : ℝ) (h : 0 ≤ x) (h' : x < 1) :
    HasSum (fun n : ℕ => x^(n+1)) (x/(1-x)) := by
  simpa [pow_succ,div_eq_mul_inv,mul_comm] using (hasSum_geometric_of_lt_one h h').mul_left x

/-- The contribution proportional to separation comes from overlaps strictly
between the two endpoints. This sums their exact coefficient. -/
theorem sum_hop {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    HasSum (fun n : ℕ => a^(2*(n+1))*overlapVariance a b (n+1)/16) (hop a b) := by
  have a2 : a^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr ha') (show 0 < 1+a by linarith)]
  have a4 : a^4 < 1 := by nlinarith [mul_pos (sub_pos.mpr a2) (show 0 < 1+a^2 by positivity)]
  have ab : a^2*b < 1 := (by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hb')] : a^2*b ≤ a^2).trans_lt a2
  have h := (((geometric_one (a^2) (sq_nonneg _) a2).add ((geometric_one (a^2*b) (by positivity) ab).mul_left 3)).sub
    ((geometric_one (a^4) (by positivity) a4).mul_left 4)).mul_right (1/64:ℝ)
  convert h using 1
  all_goals first | rfl | (funext n; simp only [overlapVariance,mul_pow,pow_mul]; ring_nf) | (unfold hop; ring)

def rescaled (a b u v : ℝ) :=
  (a^2/(u*(1+a)) + 3*(a^2*b)/(u*(1+a)+a^2*v) - 4*a^4/(u*(1+a)*(1+a^2)))/64

theorem rescale_id {a b β : ℝ}  :
    hop a b / β = rescaled a b (β*(1-a)) (β*(1-b)) := by
  have e₁ : β*(1-a)*(1+a) = (1-a^2)*β := by ring
  have e₂ : β*(1-a)*(1+a)+a^2*(β*(1-b)) = (1-a^2*b)*β := by ring
  have e₃ : β*(1-a)*(1+a)*(1+a^2) = (1-a^4)*β := by ring
  unfold hop rescaled
  rw [e₃,e₂,e₁]
  simp only [div_mul_eq_div_div]
  ring

theorem scaling_limit {I : Type*} {p : Filter I} (a b β : I → ℝ)
    (ha : Tendsto a p (𝓝 1)) (hb : Tendsto b p (𝓝 1))
    (u : Tendsto (fun i => β i*(1-a i)) p (𝓝 (3/2)))
    (v : Tendsto (fun i => β i*(1-b i)) p (𝓝 4)) :
    Tendsto (fun i => hop (a i) (b i)/β i) p (𝓝 (1/672)) := by
  simp_rw [rescale_id]
  have H : Tendsto (fun i => rescaled (a i) (b i) (β i*(1-a i)) (β i*(1-b i))) p
      (𝓝 (rescaled 1 1 (3/2) 4)) := by
    unfold rescaled
    apply Filter.Tendsto.div_const
    apply Filter.Tendsto.sub
    · apply Filter.Tendsto.add
      · exact (ha.pow 2).div (u.mul (tendsto_const_nhds.add ha)) (by norm_num)
      · exact (tendsto_const_nhds.mul ((ha.pow 2).mul hb)).div
          ((u.mul (tendsto_const_nhds.add ha)).add ((ha.pow 2).mul v)) (by norm_num)
    · exact (tendsto_const_nhds.mul (ha.pow 4)).div
        ((u.mul (tendsto_const_nhds.add ha)).mul (tendsto_const_nhds.add (ha.pow 2))) (by norm_num)
  norm_num [rescaled] at H ⊢
  exact H

end
end YangMillsPlaquetteHop
