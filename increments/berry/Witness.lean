import Wide
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (swap_gap equal_actions exchange monotone_gap avg_le)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (H1 lower)

theorem cost (m : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (w : 0 < gap m a b c d) : b*c < ((m:ℝ)+1)*a*d := by
  unfold gap at w
  rw [swap_gap] at w
  have hl := (lower m c d a b hc hd ha hb).trans_lt (neg_pos.mp w)
  field_simp at hl
  linarith only [hl]

lemma upper (m : ℕ) (p r c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (h : ((m:ℝ)+2)*p ≤ 1)
    (w : 0 < gap m (p*r) ((1-p)*r+1) c d) :
    c + c/((1-p)*r) < d := by
  have hf := sub_pos.mpr hp1
  have bound := cost m (p*r) ((1-p)*r+1) c d (by positivity) (by positivity) hc hd w
  have hu := mul_le_mul_of_nonneg_right h (show 0 ≤ r*d by positivity)
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  linarith only [hu,bound]

lemma opposed (n : ℕ) (a b u v c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (hd : 0 < d) (hs : u+v ≤ a+b)
    (h : b * (u+v+n) ≤ v * (a+b+n)) :
    pullFirst n u v c d - pullSecond n u v c d ≤
      pullFirst n a b c d - pullSecond n a b c d := by
  induction n generalizing a b u v c d with
  | zero =>
    simp only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one]
    refine sub_le_sub ?_ le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [Nat.cast_zero, add_zero] at h
    linarith
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have hmean : u/(u+v) ≤ a/(a+b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rcases le_total v b with h' | h'
      · nlinarith only [h,mul_le_mul_of_nonneg_right h' (show 0 ≤ (n:ℝ)+1 by positivity)]
      · nlinarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ u+v by positivity),
          mul_le_mul_of_nonneg_left hs hv.le]
    have hdil : b*(u+v+(n:ℝ)) ≤ v*(a+b+(n:ℝ)) := by
      rcases le_total v b with h' | h'
      · linarith
      exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hv.le)
    rw [exchange n _ _ _ _ (by positivity) (by positivity),
        exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · rw [show b/(a+b) = 1-a/(a+b) by field_simp; ring,
          show v/(u+v) = 1-u/(u+v) by field_simp; ring]
      apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hmean
      · exact max_le_max_right _ (ih _ _ _ _ _ _ (by positivity) hb (by positivity) hv hc hd
          (by linarith) (by linarith))
      · exact max_le_max_right _ (ih _ _ _ _ _ _ ha (by positivity) hu (by positivity) hc hd
          (by linarith) (by linarith))
      · apply max_le_max_right
        exact monotone_gap _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg
          (ih a b u v (c+1) d ha hb hu hv (by positivity) hd hs hdil))) (by positivity))
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg
          (ih a b u v c (d+1) ha hb hu hv hc (by positivity) hs hdil))) (by positivity))

lemma reach (m : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a+b ≤ c+d) (w : 0 < gap m a b c d) : b*(c+d+m) < d*(a+b+m) := by
  by_contra! h
  have hh := opposed m c d a b c d hc hd ha hb hc hd ht h
  rw [equal_actions m c d, sub_self] at hh
  exact w.not_ge hh

lemma reach_bound (m : ℕ) (p r c d : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hc : 0 < c) (hd : 0 < d)
    (ht : r+1 < c+d) (hq : p < c/(c+d))
    (w : 0 < gap m (p*r) ((1-p)*r+1) c d) :
    p*(c+d) + m < (1-p)*m*(c+d-r) := by
  have hf := sub_pos.mpr hp1
  have hh := reach m (p*r) ((1-p)*r+1) c d (by positivity) (by positivity) hc hd
    (by linarith) w
  have hq' := (lt_div_iff₀ (by positivity : 0 < c+d)).mp hq
  linarith only [hh, mul_lt_mul_of_pos_right hq' (show 0 < r+1+(m:ℝ) by positivity)]

end BerryShift
#print axioms BerryShift.cost
#print axioms BerryShift.upper
#print axioms BerryShift.reach_bound
