import Harmonic
import Witness

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (H1)

lemma rational_cap (r : ℝ) (hr : 0 < r) :
    r/(r+1) - ((2:ℝ)/7)*(r*(r+1))/((r+2)*(r+2)) ≤ 3/4 := by
  field_simp
  linarith only [show 0 ≤ r^3 by positivity, show 0 ≤ r^2 by positivity,hr]

lemma scalar (r c d p n : ℝ) (hr : 0 < r) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (hp1 : p < 1) (ht : r+1 < c+d) (hn : 4 ≤ n)
    (h : (n+2)*p ≤ 1)
    (w : c/d + n*(p*r)*c/((r+2)*(c+d+1)) < (n+1)*(p*r)/((1-p)*r+1)) :
    7*c < 3*(c+d) := by
  by_contra! big
  have e : 3/4 ≤ c/d := by rw [le_div_iff₀ hd]; linarith
  have x : (n+1)*(p*r)/((1-p)*r+1) ≤ (n+2)*p*(r/(r+1)) := by
    have hf := sub_pos.mpr hp1
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : (n+1)*(r+1) ≤ (n+2)*((1-p)*r+1) := by
      linarith only [mul_le_mul_of_nonneg_right h hr.le]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ p*r by positivity)]
  have y : (n+2)*p*(((2:ℝ)/7)*(r*(r+1))/((r+2)*(r+2))) ≤
      n*(p*r)*c/((r+2)*(c+d+1)) := by
    have u : 3*(r+1)*(c+d+1) ≤ 7*c*(r+2) := by
      linarith only [mul_le_mul_of_nonneg_right big (show 0 ≤ r+2 by positivity),ht]
    have v : 2*(n+2)*(r+1)*(c+d+1) ≤ 7*n*c*(r+2) := by
      linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ n by linarith),
        mul_le_mul_of_nonneg_right hn (show 0 ≤ (r+1)*(c+d+1) by positivity)]
    field_simp
    linarith only [v]
  have nn : 0 ≤ n := by linarith
  have hv := mul_le_mul_of_nonneg_left (rational_cap r hr)
    (show 0 ≤ (n+2)*p by positivity)
  linarith only [hv,e,w,h,x,y]

theorem seven (m : ℕ) (p r c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hm : 4 ≤ m)
    (ht : r+1 < c+d) (h : ((m:ℝ)+2)*p ≤ 1)
    (w : 0 < gap m (p*r) ((1-p)*r+1) c d) : 7*c < 3*(c+d) := by
  have hf := sub_pos.mpr hp1
  have bound := improved_cost m (p*r) ((1-p)*r+1) c d (by positivity) (by positivity) hc hd w
  apply scalar r c d p m hr hc hd hp hp1 ht (by exact_mod_cast hm) h
  rw [lt_div_iff₀ (by positivity)]
  rw [show p*r+((1-p)*r+1)+1 = r+2 by ring] at bound
  rw [add_mul,mul_comm (c/d),div_mul_eq_mul_div]
  refine lt_of_eq_of_lt ?_ bound
  ring

theorem limited (h : ¬ H1) :
    ∃ (j : ℕ) (p r c d : ℝ), 4 ≤ j ∧ 0 < p ∧ p < 1 ∧ ((j:ℝ)+2)*p ≤ 1 ∧
      0 < r ∧ 0 < c ∧ 0 < d ∧ r+1 < c+d ∧ c+d+2+extra c d < (1-p)*r+j ∧
      p < c/(c+d) ∧ 7*c < 3*(c+d) ∧ p*(c+d)+j < (1-p)*j*(c+d-r) ∧
      fresh (j+1) p r c d = 0 ∧ 0 < gap j (p*r) ((1-p)*r+1) c d := by
  obtain ⟨j,p,r,c,d,hj,hp,hp1,hb,hr,hc,hd,ht,he,hq,e,g⟩ := tighter h
  exact ⟨j,p,r,c,d,hj,hp,hp1,hb,hr,hc,hd,ht,he,hq,
    seven j p r c d hp hp1 hr hc hd hj ht hb g,
    reach_bound j p r c d hp hp1 hr hc hd ht hq g,e,g⟩

end BerryShift
#print axioms BerryShift.seven
#print axioms BerryShift.limited
