import Mathlib

namespace TwoPaths

-- p = P(X), l = P(XY), e = P(not X and (Y or a new hit)).
def gap (p l e : ℝ) := (1-p)*l-p*e
def tilt (q p : ℝ) := 1-p+q*p

theorem wired (q p l e : ℝ) :
    q*l*tilt q p-q*p*(q*l+e) = q*gap p l e := by
  unfold tilt gap
  ring

theorem branch (q p l e c y : ℝ) (hy : tilt q p*y=q*l+e) :
    tilt q p*((1-c)*l-c*e-(p-c)*y) = tilt q c*gap p l e := by
  have H := congrArg (fun r : ℝ => (p-c)*r) hy
  unfold tilt gap at *
  linarith only [H]

theorem branchBound (q p l e c y : ℝ) (hq : 0 < q)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hy : tilt q p*y=q*l+e) (h : 0 ≤ gap p l e) :
    (p-c)*y ≤ (1-c)*l-c*e := by
  have pos (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : 0 < tilt q t := by
    unfold tilt
    rcases eq_or_lt_of_le ht with rfl | hn
    · norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht1) (mul_pos hq hn)
  have H := branch q p l e c y hy
  have R := mul_nonneg (pos c hc hc1).le h
  have h' := nonneg_of_mul_nonneg_right (H.symm ▸ R : 0 ≤
    tilt q p*((1-c)*l-c*e-(p-c)*y)) (pos p hp hp1)
  linarith

-- Full identification has p=1. The last three branches share y.
theorem combine (s t u v p a b c x y : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : p ≤ 1) (ha : p ≤ a) (hb : p ≤ b)
    (hs : s+t+u+v=1) (hc : c=s*p+t*a+u*b+v) (hy : x ≤ y) (hs0 : 0 ≤ s) :
    0 ≤ s*((p-c)*x)+t*((a-c)*y)+u*((b-c)*y)+v*((1-c)*y) := by
  have hpc : p ≤ c := by
    linarith only [hc, congrArg (fun z : ℝ => p*z) hs,
      mul_nonneg ht (sub_nonneg.mpr ha), mul_nonneg hu (sub_nonneg.mpr hb),
      mul_nonneg hv (sub_nonneg.mpr hp)]
  have H : 0 ≤ s*(c-p)*(y-x) :=
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hpc)) (sub_nonneg.mpr hy)
  linarith only [H, congrArg (fun z : ℝ => z*y) hc,
    congrArg (fun z : ℝ => c*y*z) hs]

theorem split (a b c t l0 la lb lc lt : ℝ) :
    l0+a*la+b*lb+c*lc+t*lt =
    (l0+c*lc)+a*(la+c*lt)+b*(lb+c*lt)+(t-c*(a+b))*lt := by ring

theorem shared (p w f g : ℝ) (hp : 0 ≤ p) (hw : 0 ≤ w) (hg : g ≤ f) :
    0 ≤ w*(p*f)-p*(w*g) := by
  linarith only [mul_nonneg (mul_nonneg hw hp) (sub_nonneg.mpr hg)]

#print axioms wired
#print axioms branch
#print axioms branchBound
#print axioms combine
#print axioms split
#print axioms shared
end TwoPaths
