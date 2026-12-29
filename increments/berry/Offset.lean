import Bound

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (symmetric_exchange monotone_gap swap_gap avg_le)
noncomputable section

abbrev spread (x s y : ℝ) : ℝ :=
  x * max ((x*s+1)/(s+1)-y) 0 + (1-x)*max (x*s/(s+1)-y) 0

lemma formula (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    gap 1 a b c d = spread (a/(a+b)) (a+b) (c/(c+d)) -
      spread (c/(c+d)) (c+d) (a/(a+b)) := by
  unfold gap spread
  rw [symmetric_exchange 0 a b c d (by positivity) (by positivity)]
  simp only [pullFirst,pullSecond,value,add_zero,mul_zero,mul_one]
  rw [div_mul_cancel₀ a (show a+b ≠ 0 by positivity),div_mul_cancel₀ c (show c+d ≠ 0 by positivity),
    show a+1+b=a+b+1 by ring,show a+(b+1)=a+b+1 by ring,
    show c+1+d=c+d+1 by ring,show c+(d+1)=c+d+1 by ring]

lemma split (x s y : ℝ) (hx : 0 < x) (hs : 0 < s) :
    x-y+(1-x)*max (y-x*s/(s+1)) 0 ≤ spread x s y := by
  have hm : x*((x*s+1)/(s+1)-y)+(1-x)*(x*s/(s+1)-y) = x-y := by field_simp; ring
  have hf : max (x*s/(s+1)-y) 0 = x*s/(s+1)-y+max (y-x*s/(s+1)) 0 := by
    rcases le_total y (x*s/(s+1)) with e | e
    · rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e),add_zero]
    rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e)]; ring
  unfold spread
  rw [hf]
  linarith only [hm,mul_le_mul_of_nonneg_left
    (le_max_left ((x*s+1)/(s+1)-y) 0) hx.le]

lemma below (x s y t : ℝ) (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (hs : 0 < s) (ht : 0 < t) (hle : y ≤ x*s/(s+1))
    (h : (1-x)*s ≤ t+1+y*t) :
    x*s/(s+1)-y ≤ spread x s y - spread y t x := by
  have e : x*s/(s+1) = x-x/(s+1) := by field_simp; ring
  have d : y ≤ x := hle.trans (by rw [e]; linarith [show 0 < x/(s+1) by positivity])
  have ef : y*t/(t+1) ≤ x := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hu : y*((y*t+1)/(t+1)-x) ≤ x/(s+1) := by
    rw [show (y*t+1)/(t+1)-x = (1-x-(x-y)*t)/(t+1) by field_simp; ring,
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hx1.le)
    have h₂ := mul_le_mul_of_nonneg_left (show x/(s+1) ≤ x-y by linarith)
      (show 0 ≤ y*t by positivity)
    have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ x/(s+1) by positivity)
    rw [show x*s/(s+1) = x/(s+1)*s by ring] at h₁
    linarith only [h₁,h₂,h₃]
  have hyb : spread y t x ≤ x/(s+1) := by
    unfold spread
    rw [max_eq_right (sub_nonpos.mpr ef),mul_zero,add_zero]
    rcases le_total ((y*t+1)/(t+1)) x with z | z
    · rw [max_eq_right (sub_nonpos.mpr z),mul_zero]; positivity
    rw [max_eq_left (sub_nonneg.mpr z)]; exact hu
  have f : x-y ≤ spread x s y :=
    (le_max_left _ _).trans (first_mart x s hs y hx.le hx1.le)
  linarith only [e,f,hyb]

lemma above (x s y t : ℝ) (hx : 0 < x) (hx1 : x < 1) (hle : y+y ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (hxy : x ≤ y)
    (h : (1-x)*s ≤ t+1+(1-y)*t) :
    x*s/(s+1)-y ≤ spread x s y - spread y t x := by
  have e : x*s/(s+1) = x-x/(s+1) := by field_simp; ring
  have hy : 0 < y := hx.trans_le hxy
  have hz := sub_pos.mpr hx1
  have tz : 0 < 1-y := by linarith
  have hys : x ≤ (y*t+1)/(t+1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hx1,mul_le_mul_of_nonneg_right hxy ht.le]
  unfold spread
  rw [max_eq_left (sub_nonneg.mpr hys),max_eq_right (sub_nonpos.mpr
    (show x*s/(s+1) ≤ y by rw [e]; linarith [show 0 < x/(s+1) by positivity])),mul_zero,add_zero]
  rcases le_total x (y*t/(t+1)) with he | he
  · rw [max_eq_left (sub_nonneg.mpr he)]
    have hm : y*((y*t+1)/(t+1)-x)+(1-y)*(y*t/(t+1)-x) = y-x := by field_simp; ring
    rw [hm]
    linarith only [e,show 0 ≤ x/(s+1) by positivity,
      mul_nonneg hx.le (le_max_right ((x*s+1)/(s+1)-y) 0)]
  rw [max_eq_right (sub_nonpos.mpr he),mul_zero,add_zero]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left ((x*s+1)/(s+1)-y) 0) hx.le
  have heq : (x*s+1)/(s+1)=x+(1-x)/(s+1) := by field_simp; ring
  have heq' : (y*t+1)/(t+1)=y+(1-y)/(t+1) := by field_simp; ring
  have h₂ : x*(1-x)/(t+1) ≤ (2-x)*(x/(s+1)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc x, mul_comm (2-x) x,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [h,mul_le_mul_of_nonneg_right hxy ht.le]) hx.le
  have h₃ : y*(1-y)/(t+1) ≤ x*(1-x)/(t+1) + (y-x)*(1-x-y) := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ 1-x-y by linarith)) ht.le]
  rw [heq,heq']
  rw [heq] at h₁
  rw [mul_div_assoc] at h₂
  rw [mul_div_assoc, mul_div_assoc] at h₃
  rw [show (1-x)/(s+1) = 1/(s+1)-x/(s+1) by ring] at h₁ ⊢
  rw [show x/(s+1) = x*(1/(s+1)) by ring] at h₁ e h₂ ⊢
  linarith only [e,h₁,h₂,h₃]

lemma middle (x s y t : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hs : 0 < s) (ht : 0 < t) (hxy : y ≤ x) (hlo : x*s/(s+1) ≤ y)
    (h : (1-x)*s ≤ t+1+y*t) (k : (1-x)*s ≤ t+1+(1-x)*t) :
    x*s/(s+1)-y ≤ spread x s y - spread y t x := by
  have e : x*s/(s+1) = x-x/(s+1) := by field_simp; ring
  have ef : y*t/(t+1) ≤ x := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hl := split x s y hx hs
  rw [max_eq_left (sub_nonneg.mpr hlo)] at hl
  have hu : spread y t x ≤ x/(s+1)+(1-x)*(y-x*s/(s+1)) := by
    unfold spread
    rw [max_eq_right (sub_nonpos.mpr ef),mul_zero,add_zero]
    rcases le_total ((y*t+1)/(t+1)) x with z | z
    · rw [max_eq_right (sub_nonpos.mpr z),mul_zero]
      exact add_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    rw [max_eq_left (sub_nonneg.mpr z),
      show (y*t+1)/(t+1)-x = (1-x-(x-y)*t)/(t+1) by field_simp; ring,
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)
    have h₂ := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hlo)
    have he : x*s/(s+1)=x/(s+1)*s := by ring
    have hm := congrArg (fun w => w * ((1-x)*s - (t+1))) e
    linarith only [h₁,h₂,hm,congrArg (fun w => w*(1-x)) he]
  linarith only [hl,hu,e]

abbrev extra (c d : ℝ) : ℝ := min c (max (d-c) 0)

lemma point (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b ≤ c+d+extra c d) : gap 0 a (b+1) c d ≤ gap 1 a b c d := by
  rcases le_or_gt b (c+d) with easy | hard
  · exact one_bound a b c d ha hb hc hd easy
  let x := a/(a+b)
  let y := c/(c+d)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hy : 0 < y := by unfold y; positivity
  have u : x*(a+b)=a := div_mul_cancel₀ _ (by positivity)
  have v : y*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  have hm : extra c d ≤ c := min_le_left _ _
  have hn : extra c d ≤ d := (min_le_right _ _).trans (max_le (by linarith) hd.le)
  have hdc : c ≤ d := by
    by_contra! hcd
    have hxz : extra c d ≤ 0 := (min_le_right _ _).trans (max_le (by linarith) le_rfl)
    linarith
  have yh : y+y ≤ 1 := by
    unfold y
    rw [← add_div,div_le_one (by positivity)]
    linarith
  have he : gap 0 a (b+1) c d = x*(a+b)/(a+b+1)-y := by
    simp only [gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,u]
    rw [show a+(b+1) = a+b+1 by ring]
  rw [he, formula a b c d ha hb hc hd]
  rcases le_total x y with ge | le
  · exact above x (a+b) y (c+d) hx hx1 yh (by positivity) (by positivity) ge (by linarith)
  rcases le_total y (x*(a+b)/(a+b+1)) with lo | hi
  · exact below x (a+b) y (c+d) hx hx1 hy (by positivity) (by positivity) lo (by linarith)
  have hxy : (x-y)*(c+d) ≤ 1 := by
    have m := (div_le_iff₀ (by positivity : 0 < a+b+1)).mp hi
    nlinarith only [m, mul_le_mul_of_nonneg_left (show c+d ≤ a+b by linarith)
      (sub_nonneg.mpr le), le,hx1]
  exact middle x (a+b) y (c+d) hx hx1 (by positivity) (by positivity) le hi
    (by linarith) (by linarith)

lemma positive_point (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b ≤ c+d+1+c) :
    max (gap 0 a (b+1) c d) 0 ≤ max (gap 1 a b c d) 0 := by
  rcases le_or_gt (gap 0 a (b+1) c d) 0 with neg | pos
  · rw [max_eq_right neg]; exact le_max_right _ _
  have x := div_mul_cancel₀ a (show a+b ≠ 0 by positivity)
  have y := div_mul_cancel₀ c (show c+d ≠ 0 by positivity)
  apply max_le_max_right
  rw [formula _ _ _ _ ha hb hc hd]
  simp only [gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,
    show a+(b+1)=a+b+1 by ring] at pos ⊢
  have hbnd := below (a/(a+b)) (a+b) (c/(c+d)) (c+d) (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
    (by positivity) (by positivity) (by rw [x]; exact (sub_pos.mp pos).le)
    (by linarith)
  rw [x] at hbnd
  exact hbnd

end
end BerryShift
#print axioms BerryShift.point
#print axioms BerryShift.positive_point
