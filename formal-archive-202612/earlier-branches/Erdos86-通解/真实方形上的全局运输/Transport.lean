import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Auxiliary arguments for the active-face flow. No conjecture imported. -/
namespace E86Transport
open Finset
noncomputable section

/-- A countable family of such multipliers gives a nonuniform strict margin. -/
theorem penalty {X : Type*} (a d : Set X → ℝ) (t : ℝ) (S U : Set X)
    (submod : d (S ∪ U) + d (S ∩ U) ≤ d S + d U)
    (pos : 0 ≤ d (S ∩ U))
    (diff : a (S ∪ U) = a S + a (U \ S))
    (optimal : d S - t*a S ≤ d (S ∪ U) - t*a (S ∪ U)) :
    t*a (U \ S) ≤ d U := by
  rw [diff] at optimal
  linarith

/-- Crossing edges become harmless under just one additional clearing. -/
theorem active (x y : ℤ) (h : x + y ≤ 0) (lo : -1 ≤ x) (lo' : -1 ≤ y)
    (act : x = 1 ∨ y = 1) : x = 1 ∧ y = -1 ∨ x = -1 ∧ y = 1 := by omega

theorem strict_lower (score opt old new' u w l : ℝ)
    (h : score = opt) (bound : score+l*u-w ≤ opt)
    (minimal : score+l*u-w = opt → old ≤ new')
    (drop : new' = old-u-w) (nonneg : 0 ≤ w) (pos : 0 < u) :
    l*u < w := by
  by_contra! n
  have eq : score+l*u-w = opt := by linarith
  linarith [minimal eq]

theorem strict_upper (s r e n : ℝ) (pos : 0 < e) (hn : 0 ≤ n)
    (score : e ≤ r*n) (slack : r < s) : e < s*n := by
  have ne : n ≠ 0 := by intro z; rw [z, mul_zero] at score; linarith
  exact score.trans_lt (mul_lt_mul_of_pos_right slack (lt_of_le_of_ne hn (Ne.symm ne)))

/-- The cost on a path counts the initial vertex once, all interiors twice. -/
theorem path_cost (w d T : ℝ) (hw : w ≤ 1) (h : d < T) :
    w+2*d ≤ 1+2*T := by linarith

/-- Combining a forward move and a reverse move preserves the distance bound. -/
theorem reverse_bound (x y w : ℝ) (h : x ≤ y+w) :
    Real.exp (-y) ≤ Real.exp w * Real.exp (-x) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Finite weighted integration of the dual inequalities. -/
theorem integrate {X Y : Type*} [Fintype X] [Fintype Y]
    (a r h : X → ℝ) (b k : Y → ℝ) (m : X → Y → ℝ) (z : ℝ)
    (hz : 0 ≤ z) (hk : ∀ j, 0 ≤ k j)
    (hr : ∀ i, 1 ≤ r i)
    (hm : ∀ i j, 0 ≤ m i j)
    (hc : ∀ i, ∑ j, m i j ≤ a i) (hd : ∀ j, ∑ i, m i j ≤ b j)
    (sx : ∀ i, (∑ j, m i j) < a i → h i = 1)
    (sy : ∀ j, (∑ i, m i j) < b j → k j ≤ z)
    (edge : ∀ i j, 0 < m i j → k j ≤ r i * h i)
    (layer : ∑ i, (r i * h i) * a i ≤ ∑ j, k j * b j) :
    ∑ i, (a i - ∑ j, m i j) ≤ z * ∑ j, b j := by
  have row : (∑ i, (a i - ∑ j, m i j)) + (∑ i, ∑ j, k j * m i j)
      ≤ ∑ i, (r i*h i) * a i := by
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro i _
    have e : (∑ j, k j*m i j) ≤ (r i*h i)*(∑ j, m i j) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rcases (hm i j).eq_or_lt with e'|p
      · rw [← e', mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (edge i j p) p.le
    rcases (hc i).eq_or_lt with full|small
    · rw [full] at e ⊢
      linarith
    · rw [sx i small] at e ⊢
      nlinarith only [e, mul_le_mul_of_nonneg_right (hr i) (sub_nonneg.mpr small.le)]
  have col : (∑ j, k j*b j) ≤ (∑ i, ∑ j, k j*m i j) + z*(∑ j, b j) := by
    rw [sum_comm (f := fun i j => k j*m i j), mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro j _
    rw [← mul_sum]
    rcases (hd j).eq_or_lt with full|small
    · rw [full]
      have bn : 0 ≤ b j := by rw [← full]; exact sum_nonneg (fun i _ => hm i j)
      linarith only [mul_nonneg hz bn]
    · have zn := le_trans (hk j) (sy j small)
      nlinarith only [mul_le_mul_of_nonneg_right (sy j small) (sub_nonneg.mpr small.le),
        mul_nonneg zn (sum_nonneg (s := univ) (f := fun i => m i j) (fun i _ => hm i j))]
  linarith only [row, layer, col]

theorem deficit (B z L R K : ℝ) (hl : L ≤ R) (hu : R ≤ K+z*B)
    (x : ℝ) (ht : x+K ≤ L) : x ≤ z*B := by linarith

theorem contraction (B T : ℝ) :
    Real.exp (-(T+Real.log 2))*B = Real.exp (-T)*B/2 := by
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem variation_step (d D cost T C : ℝ) (h : cost ≤ (1+2*T)*(d-D)) :
    cost + (1+2*(T+C))*D ≤ (1+2*T)*d + 2*C*D := by linarith

theorem near_critical (p q r l u : ℝ) (h1 : l*q ≤ r*q) (h2 : r*q ≤ u*q) (m : l*q ≤ p) (h : p ≤ u*q) :
    |p-r*q| ≤ (u-l)*q := by
  rw [abs_le]
  constructor <;> linarith

end
end E86Transport

#print axioms E86Transport.penalty
#print axioms E86Transport.active
#print axioms E86Transport.strict_lower
#print axioms E86Transport.strict_upper
#print axioms E86Transport.path_cost
#print axioms E86Transport.reverse_bound
#print axioms E86Transport.integrate
#print axioms E86Transport.deficit
#print axioms E86Transport.contraction
#print axioms E86Transport.variation_step
#print axioms E86Transport.near_critical
