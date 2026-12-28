import LensCore

/-! Continuous partner intervals for both tails. No floating point values
or square roots occur. 'Admissible' on the positive side is exactly the
disjunction tested on the width bins by the rational checker. -/
noncomputable section
namespace QuadraticLens.Planar

variable {a R s w t x y z u v : ℝ}

def Admissible (a s w : ℝ) :=
  w^2 ≤ a*(1/10+3*a/10+(2-3*a)*s^2/4) ∨
  0 ≤ (1-7*a)/10+(2*a-w)*s+(1-3*a)*s^2/2

private lemma slope {g D : ℝ} (hg : 0 < g) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (_hv : 0 ≤ v) (hv' : v ≤ 1)
    (low : D-w*s ≤ g*u^2) (high : g*v^2 ≤ D+w*s)
    (h : w^2 ≤ g*(D-g*s^2/4) ∨ g*(1-s)^2 ≤ D-w*s) :
    v ≤ u+s := by
  rcases h with h|h
  · have L : (w-g*s/2)^2 ≤ (g*u)^2 := by
      linarith only [mul_le_mul_of_nonneg_left low hg.le,h]
    have H : w-g*s/2 ≤ g*u := by
      nlinarith only [L,mul_nonneg hg.le hu]
    have R : v^2 ≤ (u+s)^2 := by
      apply le_of_mul_le_mul_left _ hg
      linarith only [high,low,mul_le_mul_of_nonneg_right H hs]
    nlinarith only [R,hu,hs]
  · have H := le_of_mul_le_mul_left (le_trans h low) hg
    nlinarith only [H,hu,hv']

private lemma small_product (hs : 0 ≤ s) (hs' : s^2 ≤ 13/50)
    (hw : w ≤ 7/20) : w*s < 3/16 := by
  have H : s < 51/100 := by nlinarith only [hs']
  linarith only [mul_le_mul_of_nonneg_right hw hs,H]

private lemma pos_height (h : Core a R) (hs : 0 ≤ s) (hs' : s^2 ≤ 13/50)
    (hw : 0 ≤ w) (hw' : w ≤ 7/20) (ht : |t| ≤ w*s)
    (hx : x = mid (1-a) - (1-a)*s^2) (hx' : R ≤ x) :
    |(-x/2+t)| ≤ R ∧ -x/2+t < 0 := by
  obtain ⟨ha,ha',hr,_,_⟩ := h
  obtain ⟨L,U⟩ := abs_le.mp ht
  have hb : 0 < 1-a := by linarith
  have h1 : 1/8 ≤ (1-a)*(3/4-mid (1-a)) := by
    unfold mid
    linarith only [mul_nonneg ha (show 0 ≤ 1/2-a by linarith),ha']
  have h2 : w^2 ≤ 49/400 := by nlinarith only [hw,hw']
  have hR : x+2*w*s ≤ 3/4 := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [h1,h2,congrArg (fun z => (1-a)*z) hx,
      sq_nonneg ((1-a)*s-w)]
  have S := small_product hs hs' hw'
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

private lemma neg_height (h : Core a R) (hs : 0 ≤ s) (hs' : s^2 ≤ 13/50)
    (ht : |t| ≤ 7/20*s) (hx : x = mid a - a*s^2) (hx' : R ≤ x)
    (hr : mid a ≤ R + a*(13/50)) :
    |x/2+t| ≤ R ∧ 0 < x/2+t := by
  obtain ⟨ha,ha',hr',_,_⟩ := h
  obtain ⟨L,U⟩ := abs_le.mp ht
  have H : s < 51/100 := by nlinarith only [hs']
  have Q : a*(51/100+s) ≤ 7/10 := by
    linarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ 51/100+s by linarith),H]
  have S := small_product hs hs' (le_refl ((7:ℝ)/20))
  have Z : x/2 + t ≤ R := by
    linarith only [hx,hr,hr',ha,U,mul_le_mul_of_nonneg_right Q
      (show 0 ≤ 51/100-s by linarith)]
  refine ⟨abs_le.mpr ⟨by linarith, Z⟩,by linarith⟩

private lemma right_up (_ha : 0 ≤ a) (ha' : a ≤ 1/2) (hs' : s^2 ≤ 13/50)
    (hw : 0 ≤ w) (hw' : w ≤ 7/20) (hx : x = mid (1-a) - (1-a)*s^2) :
    w^2 ≤ (1-a)*(mid (1-a)+x/2-(1-a)*s^2/4) := by
  have hb : 0 < 1-a := by linarith
  have ht : 3/5 ≤ mid (1-a)+x/2-(1-a)*s^2/4 := by
    unfold mid at hx ⊢
    linarith only [ha',hx,mul_le_mul_of_nonneg_left hs' hb.le]
  have H := mul_le_mul_of_nonneg_left ht hb.le
  nlinarith only [hw,hw',H,ha']

private lemma right_down (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hs' : s^2 ≤ 13/50)
    (hx : x = mid a - a*s^2) :
    (7/20:ℝ)^2 ≤ (1-a)*(mid (1-a)-x/2-(1-a)*s^2/4) := by
  have hb : 0 < 1-a := by linarith
  by_cases h : a ≤ 1/3
  · have H : 3/10-13/200 ≤ mid (1-a)-x/2-(1-a)*s^2/4 := by
      unfold mid at hx ⊢
      linarith only [h,hx,hs',mul_nonneg ha (sq_nonneg s)]
    linarith only [h,mul_le_mul_of_nonneg_left H hb.le]
  · have H : 1/4 ≤ mid (1-a)-x/2-(1-a)*s^2/4 := by
      unfold mid at hx ⊢
      linarith only [ha',hx,mul_nonneg (show 0 ≤ 3*a-1 by linarith) (sq_nonneg s)]
    linarith only [ha',mul_le_mul_of_nonneg_left H hb.le]

private lemma pos_side (h : Core a R) (hs : 0 ≤ s) (hs' : s^2 ≤ 13/50)
    (hw : 0 ≤ w) (hw' : w ≤ 7/20) (ht : |t| ≤ w*s)
    (hx : x = mid (1-a) - (1-a)*s^2) (ha : Admissible a s w)
    (hu : Width a (-x/2+t) u) (hv : Width a (-x/2-t) v) :
    v ≤ u+s := by
  obtain ⟨L,U⟩ := abs_le.mp ht
  rcases hu.active with ⟨hp,he⟩|he
  · apply slope (g := a) (D := mid a - x/2) (w := w) hp hs hu.pos hv.pos hv.small
      (by linarith only [he,L]) (by linarith only [hv.left,L])
    unfold mid at hx ⊢
    rcases ha with h₁|h₂
    · left
      linarith only [h₁,congrArg (fun y : ℝ => a*y) hx]
    · right
      linarith only [h₂,hx]
  · have hb : 0 < 1-a := by linarith [h.2.1]
    exact slope (D := mid (1-a)+x/2) (w := w) hb hs hu.pos hv.pos hv.small
      (by linarith only [he,U]) (by linarith only [hv.right,U])
      (Or.inl (right_up h.1 h.2.1 hs' hw hw' hx))

private lemma neg_side (h : Core a R) (hs : 0 ≤ s) (hs' : s^2 ≤ 13/50)
    (ht : |t| ≤ 7/20*s) (hx : x = mid a - a*s^2) (hy : 0 < x/2+t)
    (hu : Width a (x/2+t) u) (hv : Width a (x/2-t) v) :
    v ≤ u+s := by
  rcases hu.active with ⟨_,he⟩|he
  · have H : u^2 ≤ 1 := by nlinarith only [hu.pos,hu.small]
    unfold mid at he
    linarith only [hy,he,h.2.1,mul_le_mul_of_nonneg_left H h.1]
  · have hb : 0 < 1-a := by linarith [h.2.1]
    have U := (abs_le.mp ht).2
    exact slope (D := mid (1-a)-x/2) (w := 7/20) hb hs hu.pos hv.pos hv.small
      (by linarith only [he,U]) (by linarith only [hv.right,U])
      (Or.inl (right_down h.1 h.2.1 hs' hx))

theorem upper_tail (h : Core a R) (hs : 0 ≤ s) (hs' : s^2 ≤ 13/50)
    (hw : 0 ≤ w) (hw' : w ≤ 7/20) (ht : |t| ≤ w*s)
    (hx : x = mid (1-a) - (1-a)*s^2) (hx' : R ≤ x) (ha : Admissible a s w)
    (hu : Width a (-x/2+t) u) (hv : Width a (-x/2-t) v) :
    |(-x/2+t)| ≤ R ∧ |(-x/2-t)| ≤ R ∧ Tri s u v := by
  have hn : |-t| ≤ w*s := by rwa [abs_neg]
  have H := pos_height h hs hs' hw hw' ht hx hx'
  have J := pos_height h hs hs' hw hw' hn hx hx'
  rw [← sub_eq_add_neg] at J
  have q : s < 51/100 := by nlinarith only [hs']
  have H' := pos_side h hs hs' hw hw' ht hx ha hu hv
  have J' := pos_side h hs hs' hw hw' hn hx ha
    (by simpa only [← sub_eq_add_neg] using hv : Width a (-x/2 + -t) v)
    (by simpa only [sub_neg_eq_add] using hu : Width a (-x/2 - -t) u)
  exact ⟨H.1,J.1,by linarith [width_lower h H.1 hu,width_lower h J.1 hv],
    J',by linarith⟩

theorem lower_tail (h : Core a R) (hs : 0 ≤ s) (hs' : s^2 ≤ 13/50)
    (ht : |t| ≤ 7/20*s) (hx : x = mid a - a*s^2) (hx' : R ≤ x)
    (hr : mid a ≤ R + a*(13/50))
    (hu : Width a (x/2+t) u) (hv : Width a (x/2-t) v) :
    |x/2+t| ≤ R ∧ |x/2-t| ≤ R ∧ Tri s u v := by
  have hn : |-t| ≤ 7/20*s := by rwa [abs_neg]
  have H := neg_height h hs hs' ht hx hx' hr
  have J := neg_height h hs hs' hn hx hx' hr
  rw [← sub_eq_add_neg] at J
  have q : s < 51/100 := by nlinarith only [hs']
  have H' := neg_side h hs hs' ht hx H.2 hu hv
  have J' := neg_side h hs hs' hn hx (by simpa only [← sub_eq_add_neg] using J.2)
    (by simpa only [← sub_eq_add_neg] using hv : Width a (x/2 + -t) v)
    (by simpa only [sub_neg_eq_add] using hu : Width a (x/2 - -t) u)
  exact ⟨H.1,J.1,by linarith [width_lower h H.1 hu,width_lower h J.1 hv],
    J',by linarith⟩

#print axioms upper_tail
#print axioms lower_tail
end QuadraticLens.Planar
