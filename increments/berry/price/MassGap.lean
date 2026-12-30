import AllGates

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Earlier one-failure bounds, assembled from the published versions of Bound,
-- Offset, Barrier and Wide in increments/berry. The ambient namespace is local.
namespace BerryWidth
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (symmetric_exchange monotone_gap swap_gap avg_le exchange lost_one)
noncomputable section
abbrev gap (n : ℕ) (a b c d : ℝ) : ℝ :=
  pullFirst n a b c d - pullSecond n a b c d

lemma one_loss {p q t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) :
    q * max ((q*t+1)/(t+1)-p) 0 + (1-q) * max (q*t/(t+1)-p) 0 ≤
      max (q-p) 0 + p*(1-p)/(t+1) := by
  have e : q*((q*t+1)/(t+1)-p) + (1-q)*(q*t/(t+1)-p) = q-p := by
    field_simp
    ring
  have shift : q*t/(t+1) ≤ (q*t+1)/(t+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have pos : 0 ≤ p*(1-p)/(t+1) := by have := sub_pos.mpr hp1; positivity
  rcases le_or_gt p (q*t/(t+1)) with high | low
  · rw [max_eq_left (sub_nonneg.mpr (high.trans shift)),max_eq_left (sub_nonneg.mpr high),e]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right pos)
  rw [max_eq_right (sub_nonpos.mpr low.le),mul_zero,add_zero]
  rcases le_or_gt ((q*t+1)/(t+1)) p with sm | lg
  · rw [max_eq_right (sub_nonpos.mpr sm),mul_zero]
    exact add_nonneg (le_max_right _ _) pos
  rw [max_eq_left (sub_nonneg.mpr lg.le)]
  rcases le_total q p with u | u
  · rw [max_eq_right (sub_nonpos.mpr u),zero_add, mul_div_assoc]
    exact mul_le_mul u (by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have he := div_mul_cancel₀ (1-p) (show t+1 ≠ 0 by positivity)
      nlinarith only [he,mul_le_mul_of_nonneg_right u ht.le]
      ) (sub_nonneg.mpr lg.le) hp.le
  · rw [max_eq_left (sub_nonneg.mpr u)]
    have hr : (1-q)*(p-q*t/(t+1)) ≤ (1-p)*(p/(t+1)) :=
      mul_le_mul (by linarith) (by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
        nlinarith) (by linarith) (by linarith)
    rw [← mul_div_assoc,mul_comm (1-p)] at hr
    linarith only [e,hr]

lemma first_mart (p s : ℝ) (hs : 0 < s) (q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    max (p-q) 0 ≤ p * max ((p*s+1)/(s+1)-q) 0 + (1-p) * max (p*s/(s+1)-q) 0 := by
  have he : p*((p*s+1)/(s+1)-q) + (1-p)*(p*s/(s+1)-q) = p-q := by
    field_simp
    ring
  have hf := sub_nonneg.mpr hp1
  apply max_le
  · exact he.ge.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hf))
  exact add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hf (le_max_right _ _))

lemma one_bound (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b ≤ c+d) : gap 0 a (b+1) c d ≤ gap 1 a b c d := by
  let p := a/(a+b)
  let q := c/(c+d)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ep : p*(a+b)=a := div_mul_cancel₀ _ (by positivity)
  have eq : q*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  have f := first_mart p (a+b) (by positivity) q hp.le hp1.le
  have g := one_loss (q := q) hp hp1 (add_pos hc hd)
  rw [ep] at f
  rw [eq] at g
  have hg := sub_le_sub f g
  have hv : max (p-q) 0 - max (q-p) 0 = p-q := by
    rcases le_total p q with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]; ring
    rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h')]; ring
  have hm : a/(a+b+1) = p-p/(a+b+1) := by unfold p; field_simp; ring
  have small : p*(1-p)/(c+d+1) ≤ p/(a+b+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [ep,h,hp]
  unfold gap
  rw [symmetric_exchange 0 a b c d (by positivity) (by positivity)]
  simp only [pullFirst,pullSecond,value,mul_one,mul_zero,add_zero]
  rw [show a+1+b=a+b+1 by ring,show a+(b+1)=a+b+1 by ring,
    show c+1+d=c+d+1 by ring,show c+(d+1)=c+d+1 by ring]
  exact le_trans (by linarith only [hv,hm,small] : a/(a+b+1)-q ≤
    max (p-q) 0 - (max (q-p) 0 + p*(1-p)/(c+d+1))) hg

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

lemma passage (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x : gap n (a+1) (b+1) c d ≤ gap (n+1) (a+1) b c d)
    (y : max (gap n a (b+1+1) c d) 0 ≤ max (gap (n+1) a (b+1) c d) 0)
    (u : gap n a (b+1) (c+1) d ≤ gap (n+1) a b (c+1) d)
    (v : gap n a (b+1) c (d+1) ≤ gap (n+1) a b c (d+1)) :
    gap (n+1) a (b+1) c d ≤ gap (n+2) a b c d := by
  unfold gap
  rw [exchange n _ _ _ _ (by positivity) (by positivity),
      exchange (n+1) a b c d (by positivity) (by positivity)]
  dsimp only
  apply sub_le_sub
  · rw [show b/(a+b) = 1-a/(a+b) by field_simp; ring,
        show (b+1)/(a+(b+1)) = 1-a/(a+(b+1)) by field_simp; ring]
    exact avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
      (max_le_max_right _ x) y (max_le_max_right _
        (monotone_gap _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith)))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg u)) (by positivity))
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg v)) (by positivity))

lemma clipped_passage (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x : max (gap n (a+1) (b+1) c d) 0 ≤ max (gap (n+1) (a+1) b c d) 0)
    (y : max (gap n a (b+1+1) c d) 0 ≤ max (gap (n+1) a (b+1) c d) 0)
    (u : gap n a (b+1) (c+1) d ≤ gap (n+1) a b (c+1) d)
    (v : gap n a (b+1) c (d+1) ≤ gap (n+1) a b c (d+1)) :
    gap (n+1) a (b+1) c d ≤ gap (n+2) a b c d := by
  unfold gap
  rw [exchange n _ _ _ _ (by positivity) (by positivity),
      exchange (n+1) a b c d (by positivity) (by positivity)]
  dsimp only
  apply sub_le_sub
  · rw [show b/(a+b) = 1-a/(a+b) by field_simp; ring,
        show (b+1)/(a+(b+1)) = 1-a/(a+(b+1)) by field_simp; ring]
    exact avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
      x y (max_le_max_right _
        (monotone_gap _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith)))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg u)) (by positivity))
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg v)) (by positivity))

lemma extra_one (c d : ℝ) : extra c d ≤ extra (c+1) d + 1 := by
  unfold extra
  rw [← min_add_add_right]
  exact le_min (by linarith [min_le_left c (max (d-c) 0)])
    ((min_le_right _ _).trans (max_le
      (by linarith [le_max_left (d-(c+1)) (0:ℝ)])
      (by linarith [le_max_right (d-(c+1)) (0:ℝ)])))

lemma extra_two (c d : ℝ) : extra c d ≤ extra c (d+1) :=
  min_le_min le_rfl (max_le_max_right _ (by linarith))

theorem wide (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+extra c d) : gap n a (b+1) c d ≤ gap (n+1) a b c d := by
  induction n generalizing a b c d with
  | zero => exact point a b c d ha hb hc hd (by simpa using h)
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact passage n a b c d ha hb hc hd
      (ih (a+1) b c d (by positivity) hb hc hd (by linarith))
      (max_le_max_right _ (ih a (b+1) c d ha (by positivity) hc hd (by linarith)))
      (ih a b (c+1) d ha hb (by positivity) hd (by linarith))
      (ih a b c (d+1) ha hb hc (by positivity) (by linarith))

theorem plus (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+1+extra c d) :
    max (gap n a (b+1) c d) 0 ≤ max (gap (n+1) a b c d) 0 := by
  induction n generalizing a b with
  | zero => exact positive_point a b c d ha hb hc hd (by norm_num at h; linarith [show extra c d ≤ c from min_le_left _ _])
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact max_le_max_right _ (clipped_passage n a b c d ha hb hc hd
      (ih (a+1) b (by positivity) hb (by linarith))
      (ih a (b+1) ha (by positivity) (by linarith))
      (wide n a b (c+1) d ha hb (by positivity) hd (by linarith))
      (wide n a b c (d+1) ha hb hc (by positivity) (by linarith)))

theorem strong (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hne : n ≠ 0) (h : b+n ≤ c+d+1+extra c d) :
    gap n a (b+1) c d ≤ gap (n+1) a b c d := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact clipped_passage n a b c d ha hb hc hd
      (plus n (a+1) b c d (by positivity) hb hc hd (by linarith))
      (plus n a (b+1) c d ha (by positivity) hc hd (by linarith))
      (wide n a b (c+1) d ha hb (by positivity) hd (by linarith))
      (wide n a b c (d+1) ha hb hc (by positivity) (by linarith))

theorem plus_two (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+2+extra c d) (hm : a/(a+b) ≤ c/(c+d)) :
    max (gap n a (b+1) c d) 0 ≤ max (gap (n+1) a b c d) 0 := by
  induction n generalizing b with
  | zero =>
    have hl : gap 0 a (b+1) c d ≤ 0 := by
      have m := monotone_gap 0 a (b+1) a b c d ha hb hc hd le_rfl (by linarith)
      exact m.trans (by simpa [pullFirst,pullSecond,value] using hm)
    rw [max_eq_right hl]
    exact le_max_right _ _
  | succ n ih =>
    rw [Nat.cast_succ] at h
    by_cases hn : n = 0
    · subst n
      have hz : gap 1 a (b+1) c d ≤ 0 := lost_one a b c d ha hb hc hd hm
      exact max_le (hz.trans (le_max_right _ _)) (le_max_right _ _)
    apply max_le_max_right
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact clipped_passage n a b c d ha hb hc hd
      (plus n (a+1) b c d (by positivity) hb hc hd (by linarith))
      (ih (b+1) (by positivity) (by linarith)
        ((div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)).trans hm))
      (strong n a b (c+1) d ha hb (by positivity) hd hn (by linarith))
      (strong n a b c (d+1) ha hb hc (by positivity) hn (by linarith))

end
end BerryWidth
#print axioms BerryWidth.plus_two

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The earlier matched-observation bound from Witness.lean.
namespace BerryWidth
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (swap_gap equal_actions exchange monotone_gap avg_le)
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

end BerryWidth
#print axioms BerryWidth.reach


-- Liuning Peng (@Magicalliuning), with OpenAI Codex. The joint histories
-- follow the exchanges of TommyMaHaoKun and JasonZhu314. Retain the entire
-- initial mass difference when the first observed mean crosses the center.
namespace BerryDrift
open BerryLow BerryBuffer
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le finite_range)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

def Reach (n : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∀ i : ℕ, 1 < r*i → s X+n ≤ s Y+max (7:ℝ) (2*(i:ℝ)+2)

structure Record (X A : Arm) (i k : ℕ) : Prop where
  count : 1 ≤ k
  limit : k ≤ i
  mass : s A = s X+i
  success : A.a = X.a + k

variable {X Y A B C Z : Arm} {i j k l n h : ℕ} {r : ℝ}

lemma Record.first (X : Arm) : Record X (W X) 1 1 := by
  exact ⟨le_rfl,le_rfl,by rw [sW,Nat.cast_one],by simp [W]⟩

lemma Record.up (h : Record X A i k) : Record X (W A) (i+1) (k+1) := by
  refine ⟨Nat.zero_lt_succ _,Nat.succ_le_succ h.limit,?_,?_⟩
  · rw [sW,h.mass,Nat.cast_succ,add_assoc]
  change A.a+1=_
  rw [h.success,Nat.cast_succ,add_assoc]

lemma Record.down (h : Record X A i k) : Record X (D A) (i+1) k :=
  ⟨h.count,by have := h.limit;omega,by rw [sD,h.mass,Nat.cast_succ,add_assoc],h.success⟩

lemma Record.center (h : Record X A i k) (o : p X = r) :
    lead r A = k-r*i := by
  have e : r*s X = X.a := by rw [← o,ps]
  rw [lead,h.mass,h.success]
  linarith only [e]

lemma Record.ge (h : Record X A i k) (o : p X = r) (q : r*i ≤ k) : r ≤ p A := by
  rw [p,le_div_iff₀ (s_pos A)]
  apply sub_nonneg.mp
  change 0 ≤ lead r A
  rw [h.center o]
  exact sub_nonneg.mpr q

lemma Record.lt (h : Record X A i k) (o : p X = r) (q : (k:ℝ) < r*i) : p A < r := by
  rw [p,div_lt_iff₀ (s_pos A)]
  apply sub_neg.mp
  change lead r A < 0
  rw [h.center o]
  exact sub_neg.mpr q

lemma Record.lead_order (o : Assignment X Y r) (left : Record X A i k)
    (right : Record Y C i k) (hi : r*i ≤ k) : p C ≤ p A :=
  mean_order (by rw [left.mass,right.mass];exact add_le_add o.order le_rfl)
    (by rw [left.center o.small,right.center o.large])
    (by rw [right.center o.large];exact sub_nonneg.mpr hi)


lemma reach_real (o : Assignment X Y r)
    (len : r*((n:ℝ)+s X-s Y-2) ≤ 2) : Reach n X Y r := by
  intro i good
  apply le_trans _ (add_le_add (le_refl (s Y)) (le_max_right (7:ℝ) (2*i+2)))
  apply le_of_mul_le_mul_left _ o.pos
  linarith only [len,good]

lemma reach_floor (o : Assignment X Y r) :
    Reach n X Y r ↔ s X+n ≤ s Y+max 7 (2*(⌊1/r⌋₊ : ℝ)+4) := by
  have r0 := o.pos
  constructor
  · intro h
    have high : 1 < r*((⌊1/r⌋₊+1:ℕ):ℝ) := by
      rw [Nat.cast_succ,mul_comm]
      exact (div_lt_iff₀ r0).mp (Nat.lt_floor_add_one _)
    have lim := h _ high
    rw [Nat.cast_succ,show 2*((⌊1/r⌋₊:ℝ)+1)+2=2*(⌊1/r⌋₊:ℝ)+4 by ring] at lim
    exact lim
  intro low j good
  have t : ⌊1/r⌋₊ < j := by
    apply (Nat.floor_lt (by positivity : 0 ≤ 1/r)).mpr
    rw [div_lt_iff₀ r0,mul_comm]
    exact good
  have u : (⌊1/r⌋₊:ℝ)+1 ≤ j := by exact_mod_cast t
  exact low.trans (add_le_add le_rfl (max_le_max le_rfl (by linarith only [u])))

lemma first_bound (o : Assignment X Y r) (a : Record Y C i k)
    (drop : (k:ℝ) < r*i) (range : Reach n X Y r) :
    s X+n ≤ s C+i+3 ∧ (i ≠ 2 → s X+n ≤ s C+i+2) ∧ (i=2 → 1 < 2*r) := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast a.count
  have good := k1.trans_lt drop
  have z : (1:ℝ) < i := by
    have l := mul_le_mul_of_nonneg_right o.lt.le (Nat.cast_nonneg (α:=ℝ) i)
    linarith only [good,l]
  have i1 : 1 < i := by exact_mod_cast z
  have i2 : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
  have m := range i good
  refine ⟨?_,?_,?_⟩
  · rw [a.mass]
    rcases le_total 7 (2*(i:ℝ)+2) with l|l
    · rw [max_eq_right l] at m;linarith only [m]
    rw [max_eq_left l] at m;linarith only [m,i2]
  · intro ne
    have i3 : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
    rw [max_eq_right (show (7:ℝ) ≤ 2*(i:ℝ)+2 by linarith only [i3])] at m
    rw [a.mass]
    linarith only [m]
  rintro rfl
  push_cast at good
  linarith only [good]

/-- The two records straddle the reference mean. Their integer determinant
forces an absolute separation even when one posterior mean is arbitrarily close. -/
lemma separation (o : Assignment X Y r) (a : Record Y C i k) (b : Record X B j l)
    (hi : (k:ℝ)<r*i) (hj : r*j ≤ l) :
    1 ≤ B.a*s C-C.a*s B := by
  have j1 : (0:ℝ) < j := by
    exact_mod_cast (show 0<j by have := b.count;have := b.limit;omega)
  have det : k*j < l*i := by
    have v : (k:ℝ)*j < l*(i:ℝ) := by
      linarith only [mul_lt_mul_of_pos_right hi j1,
        mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α:=ℝ) i)]
    exact_mod_cast v
  have integral : (k:ℝ)*j+1 ≤ l*(i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt det
  have x : (l:ℝ)-r*j=lead r B := (b.center o.small).symm
  have y : (k:ℝ)-r*i=lead r C := (a.center o.large).symm
  have v := mul_nonneg (sub_nonneg.mpr hj) (s_pos Y).le
  have w := mul_nonneg (sub_nonneg.mpr hi.le) (s_pos X).le
  have pair : B.a*s C-C.a*s B =
      ((l:ℝ)-r*j)*(s Y+i)+(r*i-k)*(s X+j) := by
    rw [← a.mass,← b.mass,show r*i-k = -((k:ℝ)-r*i) by ring,x,y]
    unfold lead
    ring
  linarith only [pair,v,w,integral]

theorem crossed (o : Assignment X Y r) (a : Record Y C i k) (b : Record X B j l)
    (hi : (k:ℝ) < r*i) (hj : r*j ≤ l) (t : h+i+j ≤ n) (range : Reach n X Y r) :
    G h C B ≤ 0 := by
  have l := a.lt o.large hi
  have u := b.ge o.small hj
  obtain ⟨cap,tight,half⟩ := first_bound o a hi range
  have time : (h:ℝ)+i+j ≤ n := by exact_mod_cast t
  have short : s B+h ≤ s C+3 := by rw [b.mass];linarith only [time,cap]
  rcases le_or_gt (s B) (s C) with mass|mass
  · rw [G_swap]
    exact neg_nonpos.mpr (sub_nonneg.mpr (finite_range h B.a B.b C.a C.b
      B.ha B.hb C.ha C.hb mass (l.le.trans u) (by unfold s at short;linarith only [short])))
  by_contra! active
  have hpos : 0 < h := by
    by_contra! low
    have e : h=0 := by omega
    rw [e,G_zero] at active
    linarith only [active,l,u]
  have e : h < 3 := by
    have z : (h:ℝ) < 3 := by linarith only [mass,short]
    exact_mod_cast z
  have reach : C.b*(s B+h) < B.b*(s C+h) :=
    BerryWidth.reach h C.a C.b B.a B.b C.ha C.hb B.ha B.hb mass.le active
  have one : 1 < (h:ℝ)*(B.b-C.b) := by
    have sep := separation o a b hi hj
    unfold s at reach sep
    linarith only [reach,sep]
  have small : B.b-C.b < (1-r)*(s B-s C) := by
    have m := mul_lt_mul_of_pos_right l (s_pos C)
    have p := mul_le_mul_of_nonneg_right u (s_pos B).le
    rw [ps] at m p
    unfold s at m p ⊢
    linarith only [m,p]
  rcases eq_or_ne i 2 with i2|i2
  · have tiny : 2*(B.b-C.b)<s B-s C := by
      linarith only [small,mul_nonneg (sub_nonneg.mpr (half i2).le) (sub_nonneg.mpr mass.le)]
    rcases (show h=1 ∨ h=2 by omega) with rfl|rfl <;> push_cast at one short <;>
      linarith only [one,short,tiny]
  have lim : s B+h ≤ s C+2 := by rw [b.mass];linarith only [time,tight i2]
  have h1 : h=1 := by
    have hl : (h:ℝ)<2 := by linarith only [lim,mass]
    have hl' : h<2 := by exact_mod_cast hl
    omega
  rw [h1,Nat.cast_one,one_mul] at one
  rw [h1,Nat.cast_one] at lim
  linarith only [one,lim,small,mul_nonneg o.pos.le (sub_nonneg.mpr mass.le)]

def Legs (n h : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∀ (A C B Z : Arm) (i k j l : ℕ), Record X A i k → Record Y C i k →
    Record X B j l → Record Y Z j l → r*i ≤ k → r*j ≤ l → h+i+j ≤ n →
    G h C B ≤ G h A Z

lemma branch_compare (o : Assignment X Y r) (range : Reach n X Y r)
    (ih : Legs n h X Y r)
    (a : Record X A i k) (c : Record Y C i k)
    (b : Record X B j l) (z : Record Y Z j l) (hi : r*i ≤ k) (hj : r*j ≤ l)
    (time : h+1+i+j ≤ n) :
    posAvg h C B ≤ posAvg h A Z := by
  have u : J h (W C) B ≤ J h (W A) Z :=
    max_le_max_right _ (ih _ _ _ _ _ _ _ _ a.up c.up b z
      (by push_cast;linarith only [hi,o.lt]) hj (by omega))
  have d : J h (D C) B ≤ J h (D A) Z := by
    rcases le_or_gt (r*((i+1:ℕ):ℝ)) (k:ℝ) with stay|drop
    · exact max_le_max_right _ (ih _ _ _ _ _ _ _ _ a.down c.down b z stay hj (by omega))
    have zero := crossed o c.down b drop hj (show h+(i+1)+j ≤ n by omega) range
    exact max_le (zero.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
  exact avg_le (p_nonneg C) (p_lt C).le (Record.lead_order o a c hi) u d (J_order _ _ _)

theorem matched (o : Assignment X Y r) (range : Reach n X Y r) (h : ℕ) : Legs n h X Y r := by
  induction h with
  | zero =>
    intro A C B Z i k j l a c b z hi hj _
    rw [G_zero,G_zero]
    exact sub_le_sub (Record.lead_order o a c hi) (Record.lead_order o b z hj)
  | succ h ih =>
    intro A C B Z i k j l a c b z hi hj time
    have left := branch_compare o range ih a c b z hi hj time
    have right := branch_compare o range ih b z a c hj hi (by omega)
    rw [G_succ,G_succ,← gain_exchange,← gain_exchange]
    exact sub_le_sub left right

lemma dropped_on_axis (o : Assignment X Y r) (range : Reach n X Y r) (c : Record Y C i k)
    (drop : (k:ℝ)<r*i) (time : h+i ≤ n) : G h C X ≤ 0 := by
  have cap := (first_bound o c drop range).1
  have t : (h:ℝ)+i ≤ n := by exact_mod_cast time
  have mass : s X ≤ s C := by rw [c.mass];linarith only [o.order,Nat.cast_nonneg (α:=ℝ) i]
  rw [G_swap]
  exact neg_nonpos.mpr (sub_nonneg.mpr (finite_range h X.a X.b C.a C.b X.ha X.hb C.ha C.hb
    mass ((c.lt o.large drop).le.trans_eq o.small.symm) (by unfold s at cap;linarith only [cap,t])))

def Enough (n : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∀ (m : ℕ) (A : Arm) (i k : ℕ), Record X A i k → r*i ≤ k → m+1+i ≤ n →
    0 < G m (D Y) A → negAvg m Y A ≤ p Y * J m (W Y) A

theorem stair_axis (o : Assignment X Y r) (range : Reach n X Y r) (safe : Enough n X Y r)
    (a : Record X A i k) (c : Record Y C i k) (hi : r*i ≤ k) (time : h+i ≤ n) :
    J h C X ≤ J h A Y := by
  induction h generalizing A C i k with
  | zero =>
    unfold J
    rw [G_zero,G_zero,o.small,o.large]
    exact max_le_max_right _ (sub_le_sub (Record.lead_order o a c hi) le_rfl)
  | succ h ih =>
    have u := ih a.up c.up (by push_cast;linarith only [hi,o.lt]) (by omega)
    have d : J h (D C) X ≤ J h (D A) Y := by
      rcases le_or_gt (r*((i+1:ℕ):ℝ)) (k:ℝ) with stay|drop
      · exact ih a.down c.down stay (by omega)
      have v := dropped_on_axis o range c.down drop (show h+(i+1)≤n by omega)
      exact max_le (v.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h A Y :=
      avg_le (p_nonneg C) (p_lt C).le (Record.lead_order o a c hi) u d (J_order h A Y)
    have both := matched o range h _ _ _ _ _ _ _ _ a c (Record.first X) (Record.first Y)
      hi (by simpa using o.lt.le) (by omega)
    have neg : p Y * F h A (W Y) ≤ negAvg h C X := by
      rw [o.large,← o.small]
      exact (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg both))
        (p_nonneg X)).trans (F_cost h C X)
    rcases le_or_gt (G h (D Y) A) 0 with nonpos|strict
    · have f : F h A (D Y) = 0 := by rw [F_swap,J,max_eq_right nonpos]
      have cost : negAvg h A Y ≤ negAvg h C X := by
        rw [negAvg,f,mul_zero,add_zero]
        exact neg
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos cost
    have cost := safe h A i k a hi time strict
    rw [← F_swap h A (W Y),← gain_exchange] at cost
    have gone : G (h+1) C X ≤ 0 := by rw [G_succ];exact sub_nonpos.mpr (pos.trans (cost.trans neg))
    exact max_le (gone.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

theorem stair_prior (o : Assignment X Y r) (range : Reach n X Y r) (safe : Enough n X Y r) :
    0 ≤ G n X Y := by
  suffices all : ∀ h : ℕ, h ≤ n → 0 ≤ G h X Y from all n le_rfl
  intro h
  induction h with
  | zero => intro _; rw [G_zero,o.small,o.large,sub_self]
  | succ h ih =>
    intro le
    have v : 0 ≤ G h X (D Y) := (ih (by omega)).trans
      (G_anti h X (B:=D Y) (C:=Y) le_rfl (le_add_of_nonneg_right zero_le_one))
    have a := stair_axis o range safe (Record.first X) (Record.first Y) (by simpa using o.lt.le) le
    rw [G_succ,posAvg,negAvg,F_eq h v,mul_zero,add_zero,F_swap,o.small,o.large]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a o.pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o.lt.le) (J_nonneg _ _ _))))


lemma after_failure (b : Record X B i k) (time : h+1+i ≤ n) (range : Reach n X Y (p Y)) :
    Reach h B (D Y) (p (D Y)) := by
  intro u good
  have v := range u (good.trans_le (mul_le_mul_of_nonneg_right (pD_lt Y).le (Nat.cast_nonneg _)))
  have t : (h:ℝ)+1+i ≤ n := by exact_mod_cast time
  rw [sD,b.mass]
  linarith only [t,v]

def Test (n : ℕ) (X Y : Arm) : Prop :=
  ∀ (m : ℕ) (B : Arm), s (D Y) < s B → p Y ≤ p B →
    (m:ℝ)+1+s B ≤ n+s X → 0 < G m (D Y) B →
    negAvg m Y B ≤ p Y * J m (W Y) B

/-- Any sharper cost comparison may be substituted at the fresh failure. -/
lemma history_step (o : Assignment X Y (p Y)) (range : Reach n X Y (p Y))
    (test : Test n X Y)
    (early : ∀ m i k B, Record X B i k → m+1+i ≤ n → p Y*i ≤ k →
      s B ≤ s (D Y) → 0 ≤ G m B (D Y)) : 0 ≤ G n X Y := by
  apply stair_prior o range
  intro m B i k b good time pos
  have mass : s (D Y) < s B := lt_of_not_ge fun le => by
    have g := early m i k B b time good le
    rw [G_swap] at g
    exact pos.not_ge (neg_nonneg.mp g)
  have t : (m:ℝ)+1+i ≤ n := by exact_mod_cast time
  exact test m B mass (b.ge o.small good) (by rw [b.mass];linarith only [t]) pos

theorem at_most_one (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (range : Reach n X Y (p Y)) (unit : Y.a ≤ 1) : 0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    have reach : Reach n U Y (p Y) := by unfold Reach;rw [eq];exact range
    apply le_trans _ (G_mono n Y ua ub)
    apply history_step o reach
    · intro m B mass cmp _ pos
      have low : Y.a ≤ B.a := by
        rw [← ps Y,← ps B]
        exact mul_le_mul cmp (by rw [sD] at mass;linarith) (s_pos Y).le (p_nonneg B)
      exact gain_cost (unit_gain m unit low) pos
    intro m i k B b time good low
    exact ih m (by omega) B (D Y) low ((pD_lt Y).le.trans (b.ge me good))
      (after_failure b time reach) unit

theorem unit_range (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ord : a+b ≤ c+d) (mean : c/(c+d) ≤ a/(a+b)) (unit : c ≤ 1)
    (time : a+b+n ≤ c+d+max 7 (2*(⌊1/(c/(c+d))⌋₊:ℝ)+4)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let X : Arm := ⟨a,b,ha,hb⟩
  let Y : Arm := ⟨c,d,hc,hd⟩
  obtain ⟨U,eq,me,ua,ub⟩ := lower_arm (A:=X) (B:=Y) mean
  have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
  have reach : Reach n U Y (p Y) := (reach_floor o).mpr (by rw [eq];exact time)
  exact sub_nonneg.mp ((at_most_one n U Y o.order me.ge reach unit).trans (G_mono n Y ua ub))

end
end BerryDrift
#print axioms BerryDrift.reach_floor
#print axioms BerryDrift.crossed
#print axioms BerryDrift.matched
#print axioms BerryDrift.stair_prior
#print axioms BerryDrift.history_step
#print axioms BerryDrift.at_most_one
#print axioms BerryDrift.unit_range


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Move the active comparison to a window translated by the prior masses.
namespace BerryDrift
open BerryLow BerryBuffer BerryConnect
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3 (H2 H3)
noncomputable section

def Early : Prop :=
  ∀ (n : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a+b ≤ c+d → c/(c+d) ≤ a/(a+b) →
    ((n:ℝ)+(a+b)-(c+d))*(c/(c+d)) ≤ 2 → pullSecond n a b c d ≤ pullFirst n a b c d

def Late : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a/(a+b)=c/(c+d) → a+b < c+d → c+d+4 < a+b+((k:ℝ)+1) →
    2 < ((k:ℝ)+1+(a+b)-(c+d))*(c/(c+d)) →
    pullSecond k a b c d ≤ pullFirst k a b c d →
    pullFirst k a b (c+1) d < pullSecond k a b (c+1) d →
    a*(pullSecond k a b (c+1) d-pullFirst k a b (c+1) d) ≤
      a*(pullFirst k (a+1) b c d-pullSecond k (a+1) b c d) +
      b*max (pullFirst k a (b+1) c d-pullSecond k a (b+1) c d) 0

lemma no_event (pay : H2) (n : ℕ) : ¬ ExceptionAt n := by
  rintro ⟨m,x,y,u,v,pos,_,hx,hy,hu,hv,w,l,o,r,s,g,f,bad⟩
  exact bad.not_ge (pay m x y u v pos hx hy hu hv w l o r s g f)

theorem transfer (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (time : p Y*((n:ℝ)+s X-s Y) ≤ 2) (no : ¬ ExceptionAt n) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    have reach : Reach n U Y (p Y) := reach_real o (by
      rw [eq]
      linarith only [time,p_pos Y])
    apply le_trans _ (G_mono n Y ua ub)
    apply history_step o reach
    · intro m B mass cmp bound pos
      have kn : m < n := by
        rw [sD] at mass
        have u : (m:ℝ) < n := by linarith only [bound,mass,o.order]
        exact_mod_cast u
      have h : p Y*((m:ℝ)+1+(s B-s Y)) ≤ 2 := by
        apply le_trans (mul_le_mul_of_nonneg_left _ (p_nonneg Y)) time
        linarith only [bound,eq]
      by_contra! bad
      exact no (extract kn cmp mass h pos bad)
    intro m i k B b before good low
    have kn : m < n := by omega
    have bound : p (D Y)*((m:ℝ)+s B-s (D Y)) ≤ 2 := by
      have t : (m:ℝ)+1+i ≤ n := by exact_mod_cast before
      have gap : (m:ℝ)+s B-s (D Y) ≤ (n:ℝ)+s X-s Y := by
        rw [sD,b.mass]
        linarith only [eq,t]
      rcases le_total 0 ((m:ℝ)+s B-s (D Y)) with l|l
      · exact (mul_le_mul (pD_lt Y).le gap l (p_nonneg Y)).trans time
      exact (mul_nonpos_of_nonneg_of_nonpos (p_nonneg _) l).trans (by norm_num)
    apply ih m kn B (D Y) low ((pD_lt Y).le.trans (b.ge me good)) bound
    rintro ⟨j,x,y,u,v,p0,jm,tail⟩
    exact no ⟨j,x,y,u,v,p0,jm.trans kn,tail⟩

theorem early_from_gate (pay : H2) : Early := by
  intro n a b c d ha hb hc hd hm he len
  exact sub_nonneg.mp (transfer n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he
    (by rw [mul_comm];exact len) (no_event pay n))

lemma late_of_full (h : Full) : Late := by
  intro k a b c d ha hb hc hd eq ord edge large
  have u : 2 < ((k:ℝ)+1)*(c/(c+d)) := large.trans_le
    (mul_le_mul_of_nonneg_right (by linarith only [ord]) (by positivity))
  exact late_necessary h k a b c d ha hb hc hd eq ord edge u

theorem split_exact : Full ↔ Early ∧ Late := by
  constructor
  · exact fun h => ⟨fun n a b c d ha hb hc hd hm he _ => h n a b c d ha hb hc hd hm he,
      late_of_full h⟩
  rintro ⟨early,late⟩
  apply high_iff.mpr
  intro k a b c d ha hb hc hd he ord _ _ _ _
  suffices all : ∀ n, pullSecond n a b c d ≤ pullFirst n a b c d from all (k+1)
  intro n
  induction n with
  | zero => simpa only [pullFirst,pullSecond,value,mul_zero,add_zero,mul_one] using he.ge
  | succ j prev =>
    rcases le_or_gt (((j:ℝ)+1+(a+b)-(c+d))*(c/(c+d))) 2 with h|h
    · exact early _ _ _ _ _ ha hb hc hd ord.le he.ge (by rwa [Nat.cast_succ])
    rcases le_or_gt (a+b+((j:ℝ)+1)) (c+d+4) with close|wide
    · exact OMA.R_finance_berry_two_armed_bandit_R3.finite_range _ _ _ _ _ ha hb hc hd
        ord.le he.ge (by rwa [Nat.cast_succ])
    have good := OMA.R_finance_berry_two_armed_bandit_R3.monotone_gap j a b (a+1) b c d ha hb hc hd
      (le_add_of_nonneg_right zero_le_one) le_rfl
    have left : 0 ≤ pullFirst j (a+1) b c d - pullSecond j (a+1) b c d :=
      (sub_nonneg.mpr prev).trans good
    have down := OMA.R_finance_berry_two_armed_bandit_R3.monotone_gap j c (d+1) c d a b hc hd ha hb le_rfl
      (le_add_of_nonneg_right zero_le_one)
    rw [OMA.R_finance_berry_two_armed_bandit_R3.swap_gap j c (d+1) a b,
        OMA.R_finance_berry_two_armed_bandit_R3.swap_gap j c d a b] at down
    have v : -(pullFirst j a b c (d+1)-pullSecond j a b c (d+1)) ≤ 0 :=
      down.trans (neg_nonpos.mpr (sub_nonneg.mpr prev))
    apply sub_nonneg.mp
    rw [OMA.R_finance_berry_two_armed_bandit_R3.exchange j a b c d (add_pos ha hb) (add_pos hc hd)]
    dsimp only
    rw [max_eq_left left,max_eq_right v,mul_zero,add_zero,← he,sub_nonneg]
    rcases le_or_gt (pullSecond j a b (c+1) d) (pullFirst j a b (c+1) d) with nonneg|bad
    · rw [max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr nonneg)),mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) left)
        (mul_nonneg (by positivity) (le_max_right _ _))
    have w := late j a b c d ha hb hc hd he ord wide h prev bad
    rw [max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr bad.le)),neg_sub,
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right w (add_pos ha hb).le


theorem translated_reduction (pay : H2) (late : Late) : Full :=
  split_exact.mpr ⟨early_from_gate pay,late⟩

end
end BerryDrift
#print axioms BerryDrift.transfer
#print axioms BerryDrift.early_from_gate
#print axioms BerryDrift.split_exact
#print axioms BerryDrift.translated_reduction

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The index n counts pulls after the first, so a gap of seven here means
-- eight total pulls plus the difference of the prior masses.
namespace BerryDrift
open BerryLow BerryBuffer BerryWidth
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma late_cost {m : ℕ} {Y B : Arm}
    (cmp : p Y ≤ p B) (pos : 0 < G m (D Y) B)
    (bad : p Y*J m (W Y) B < negAvg m Y B) :
    s B+2+extra B.a B.b < Y.b+m := by
  by_contra! low
  have j : J m (D Y) B ≤ J (m+1) Y B :=
    plus_two m Y.a Y.b B.a B.b Y.ha Y.hb B.ha B.hb low cmp
  have h : gain m Y B := (mul_le_of_le_one_left (J_nonneg _ _ _)
    (sub_le_self _ (p_nonneg Y))).trans j
  exact bad.not_ge (gain_cost h pos)

lemma long_charge {m : ℕ} {Y B : Arm}
    (mass : s (D Y) < s B) (cmp : p Y ≤ p B)
    (pos : 0 < G m (D Y) B) (bad : p Y*J m (W Y) B < negAvg m Y B) :
    5 < m := by
  have wins : Y.a < B.a := by
    rw [← ps Y,← ps B]
    exact (mul_lt_mul_of_pos_left (show s Y<s B by rw [sD] at mass;linarith)
      (p_pos Y)).trans_le (mul_le_mul_of_nonneg_right cmp (s_pos B).le)
  have sep : Y.b+1 < B.b := lt_of_not_ge fun d =>
    pos.not_ge (G_bad m (A:=D Y) (B:=B) wins.le d)
  have high : 1 < Y.a := lt_of_not_ge fun h =>
    bad.not_ge (gain_cost (unit_gain m h wins.le) pos)
  have late := late_cost cmp pos bad
  have greater : 2 < B.a+extra B.a B.b := by
    have ca : (2:ℝ) < 2*B.a := by linarith only [high,wins]
    have ep : 0 ≤ extra B.a B.b := le_min B.ha.le (le_max_right _ _)
    rcases lt_or_ge 2 B.a with large|le
    · exact large.trans_le (le_add_of_nonneg_right ep)
    have cb : (2:ℝ)<B.b := by
      rcases le_or_gt Y.a Y.b with lo|hi
      · linarith only [high,lo,sep]
      have c : Y.a * B.b ≤ B.a * Y.b := by
        have r := (div_le_div_iff₀ (s_pos Y) (s_pos B)).mp cmp
        unfold s at r
        linarith only [r]
      have above : 2 < B.a := by
        apply lt_of_mul_lt_mul_right _ Y.hb.le
        have h := mul_lt_mul_of_pos_left sep Y.ha
        linarith only [h,c,hi,mul_lt_mul_of_pos_right high Y.hb]
      exact (above.not_ge le).elim
    unfold extra
    rw [← min_add_add_left]
    exact lt_min (by linarith only [ca]) (by linarith only [cb,le_max_left (B.b-B.a) 0])
  have h : (5:ℝ) < m := by unfold s at late;linarith only [late,greater,sep]
  exact_mod_cast h

theorem short_prior (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (short : s X+n ≤ s Y+8) (range : Reach n X Y (p Y)) : 0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    have reach : Reach n U Y (p Y) := by unfold Reach;rw [eq];exact range
    apply le_trans _ (G_mono n Y ua ub)
    apply history_step o reach
    · intro m B mass cmp bound pos
      by_contra! bad
      have six : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m from long_charge mass cmp pos bad)
      rw [sD] at mass
      linarith only [mass,six,bound,eq,short]
    intro m i k B b before good low
    have t : (m:ℝ)+1+i ≤ n := by exact_mod_cast before
    exact ih m (by omega) B (D Y) low ((pD_lt Y).le.trans (b.ge me good))
      (by rw [b.mass,sD];linarith only [t,eq,short]) (after_failure b before reach)

theorem seven_gap (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ord : a+b ≤ c+d) (mean : c/(c+d) ≤ a/(a+b))
    (short : a+b+n ≤ c+d+7) : pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply sub_nonneg.mp
  refine short_prior n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ ord mean
    (show a+b+n ≤ c+d+8 by linarith only [short]) ?_
  intro i _
  exact short.trans (add_le_add le_rfl (le_max_left _ _))

theorem eight_gap_low (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ord : a+b ≤ c+d) (mean : c/(c+d) ≤ a/(a+b))
    (short : a+b+n ≤ c+d+8) (low : c ≤ d) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply sub_nonneg.mp
  refine short_prior n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ ord mean short ?_
  intro i hit
  have small : c/(c+d) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  change 1 < c/(c+d)*(i:ℝ) at hit
  have h : (2:ℝ) < i := by
    linarith only [hit,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) i)]
  have ht : 2 < i := by exact_mod_cast h
  have i3 : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
  exact short.trans (add_le_add le_rfl ((show (8:ℝ) ≤ 2*(i:ℝ)+2 by linarith only [i3]).trans
    (le_max_right _ _)))

theorem gap_example :
    let a : ℝ := 87/10
    let b : ℝ := 203/10
    let c : ℝ := 363/10
    let d : ℝ := 847/10
    let n : ℕ := 100
    a/(a+b)=c/(c+d) ∧ a+b+n=c+d+8 ∧ 2 < ((n:ℝ)+(a+b)-(c+d))*(c/(c+d)) ∧
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,eight_gap_low 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end
end BerryDrift
#print axioms BerryDrift.long_charge
#print axioms BerryDrift.short_prior
#print axioms BerryDrift.seven_gap
#print axioms BerryDrift.eight_gap_low
#print axioms BerryDrift.gap_example
