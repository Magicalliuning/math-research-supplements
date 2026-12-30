import Inner
import Prefix

/-! Tran's inner polytope for two qutrits, with sharper rational prefix
coefficients obtained from the purity ball on the individual step spectra. -/
noncomputable section
namespace Qutrit

def noise (i : Fin 8) (s : ℝ) : Spec := fun j => s + headVec i j

theorem ball_price {x w : Spec} (hs : 0 < total x) (hc : 8*squareSum x ≤ (total x)^2)
    (hw : total w = 1) (hp : squareSum w ≤ 1) : 0 ≤ price x w := by
  by_contra! hneg
  exact hc.not_gt (negative_local hs.le hw hneg hp hs.ne').1

theorem prefix_price (i : Fin 8) (s : ℝ) {w : Spec}
    (ht : 0 < total (noise i s))
    (hc : 8 * squareSum (noise i s) ≤ (total (noise i s))^2)
    (hw : total w = 1) (hp : squareSum w ≤ 1) : -s ≤ price (headVec i) w := by
  have h := ball_price ht hc hw hp
  unfold total at hw
  simp only [noise, price, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_one] at h
  unfold price
  linarith

def fee : Fin 8 → ℝ :=
  ![1/2,954/1000,1,962/1000,850/1000,2/3,399/1000,0]

theorem fees {V : Frame} (hv : Unitary V) {w : Spec} (hw : total w = 1)
    (hb : Block V w) (i : Fin 8) : -fee i ≤ price (headVec i) w := by
  have hp := unit_purity hv hw hb
  by_cases h : i = 0
  · subst i
    have hh := price_lower hv hb 0
    rw [hw] at hh
    norm_num [fee, price, headVec, Fin.sum_univ_succ]
    linarith
  by_cases h7 : i = 7
  · subst i
    have hd : noise 7 0 = ![1,1,1,1,1,1,1,1,0] := by
      funext j
      fin_cases j <;> norm_num [noise,headVec]
    change -(0 : ℝ) ≤ _
    apply prefix_price _ _ _ _ hw hp <;> rw [hd] <;>
      norm_num [total, squareSum, Fin.sum_univ_succ]
  fin_cases i
  · exact (h rfl).elim
  case «7» => exact (h7 rfl).elim
  all_goals
    apply prefix_price _ _ _ _ hw hp <;>
      norm_num [total, squareSum, fee, noise, headVec, Fin.sum_univ_succ]

def budget (x : Spec) : ℝ := x 8 - ∑ i, gap x i * fee i

theorem budget_lower {x w : Spec} (hx : Feasible x) {V : Frame} (hv : Unitary V)
    (hw : total w = 1) (hb : Block V w) : budget x ≤ price x w := by
  have he : price x w = x 8 + ∑ i, gap x i * price (headVec i) w := by
    have hc : cost w (1 : Spec) = 1 := by simpa [cost,price,total] using hw
    change cost w x = _
    conv_lhs => rw [gap_expansion x]
    simp only [map_add,map_sum,map_smul,smul_eq_mul,hc,mul_one]
    rfl
  rw [he,budget,sub_eq_add_neg,← Finset.sum_neg_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_neg] using mul_le_mul_of_nonneg_left (fees hv hw hb i) (gap_nn hx i)

theorem budget_sep {x : Spec} (hx : Feasible x) (hc : 0 ≤ budget x) : ASep x := by
  apply (spectral_iff hx).mpr
  exact fun _ _ hv _ hw hb => hc.trans (budget_lower hx hv hw hb)

theorem gershgorin {x : Spec} (hx : Feasible x)
    (hc : x 0 + x 1 ≤ x 6 + x 7 + 2*x 8) : ASep x := by
  apply budget_sep hx
  have he : budget x = x 8 - ((x 0-x 1)/2 + (x 1-x 2)*(954/1000) +
      (x 2-x 3) + (x 3-x 4)*(962/1000) + (x 4-x 5)*(850/1000) +
      (x 5-x 6)*(2/3) + (x 6-x 7)*(399/1000)) := by
    norm_num [budget, fee, gap, Fin.sum_univ_succ]
    ring!
  rw [he]
  linarith [hx.1 (show (1 : Fin 9) ≤ 2 by decide),
    hx.1 (show (3 : Fin 9) ≤ 4 by decide),hx.1 (show (4 : Fin 9) ≤ 5 by decide),
    hx.1 (show (5 : Fin 9) ≤ 6 by decide),hx.1 (show (6 : Fin 9) ≤ 7 by decide)]

#print axioms fees
#print axioms budget_sep
#print axioms gershgorin
end Qutrit
