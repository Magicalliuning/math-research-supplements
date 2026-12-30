import ShortRect

/-! An exact one-variable minimum on a closed interval. The quadratic
coefficient can have either sign. Equalities at endpoints are retained. -/
namespace V13.Arc
open V13.ShortFan

def value (t b x : ℤ) := t*x^2+b*x
def low (t b l h : ℤ) : ℤ × ℤ :=
  if 0 < t ∧ 2*t*l ≤ -b ∧ -b ≤ 2*t*h then (-b^2,4*t)
  else (min (value t b l) (value t b h),1)

theorem leftEnd {t b l h x : ℝ} (a : l ≤ x) (c : x ≤ h)
    (q : t ≤ 0) (s : 0 ≤ t*(l+h)+b) : t*l^2+b*l ≤ t*x^2+b*x := by
  have z := mul_le_mul_of_nonpos_left c q
  have e : 0 ≤ t*(l+x)+b := by linarith only [s,z]
  linarith only [mul_nonneg (sub_nonneg.mpr a) e]

theorem edgeCase {t b l h x : ℝ} (a : l ≤ x) (c : x ≤ h)
    (out : ¬ (0 < t ∧ 2*t*l ≤ -b ∧ -b ≤ 2*t*h)) :
    min (t*l^2+b*l) (t*h^2+b*h) ≤ t*x^2+b*x := by
  rcases le_or_gt t 0 with q|q
  · rcases le_total 0 (t*(l+h)+b) with s|s
    · exact (min_le_left _ _).trans (leftEnd a c q s)
    have e : t*(x+h)+b ≤ 0 := by
      linarith only [mul_le_mul_of_nonpos_left a q,s]
    apply (min_le_right _ _).trans
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c) e]
  rcases lt_or_ge (-b) (2*t*l) with u|u
  · have e : 0 ≤ t*(l+x)+b := by
      linarith only [u,mul_le_mul_of_nonneg_left a q.le]
    apply (min_le_left _ _).trans
    linarith only [mul_nonneg (sub_nonneg.mpr a) e]
  have r : 2*t*h < -b := lt_of_not_ge fun v => out ⟨q,u,v⟩
  have e : t*(x+h)+b ≤ 0 := by
    linarith only [r,mul_le_mul_of_nonneg_left c q.le]
  apply (min_le_right _ _).trans
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c) e]

theorem lowBound (t b : ℤ) {l h : ℤ} {x : ℝ} (a : (l:ℝ) ≤ x) (c : x ≤ h) :
    0 < ((low t b l h).2:ℝ) ∧
    ((low t b l h).1:ℝ) ≤ (low t b l h).2*((t:ℝ)*x^2+b*x) := by
  unfold low
  split
  next e =>
    have p : 0 < (t:ℝ) := by exact_mod_cast e.1
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_pow]
    exact ⟨by positivity,by linarith only [sq_nonneg (2*(t:ℝ)*x+b)]⟩
  next e =>
    have neg : ¬ (0 < (t:ℝ) ∧ 2*t*(l:ℝ) ≤ -(b:ℝ) ∧ -(b:ℝ) ≤ 2*t*(h:ℝ)) :=
      fun z => e (by exact_mod_cast z)
    simp only [value,Int.cast_min,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one,one_mul]
    exact ⟨zero_lt_one,edgeCase a c neg⟩

def bottom (T : Rect) (a b c t : ℤ) : Bool :=
  let p := low t (S*b) T.xl T.xh
  let q := low t (S*c) T.yl T.yh
  decide (0 ≤ S^2*a*p.2*q.2+p.1*q.2+q.1*p.2)

theorem boxMin {T : Rect} {x y : ℝ} {a b c t : ℤ}
    (inBox : T.has x y) (pass : bottom T a b c t = true) :
    0 ≤ (S:ℝ)^2*a+S*b*x+S*c*y+t*(x^2+y^2) := by
  let p := low t (S*b) T.xl T.xh
  let q := low t (S*c) T.yl T.yh
  have z : 0 ≤ S^2*a*p.2*q.2+p.1*q.2+q.1*p.2 := of_decide_eq_true pass
  have k : 0 ≤ (S:ℝ)^2*a*p.2*q.2+(p.1:ℝ)*q.2+(q.1:ℝ)*p.2 := by exact_mod_cast z
  obtain ⟨p0,hp⟩ := lowBound t (S*b) inBox.1 inBox.2.1
  obtain ⟨q0,hq⟩ := lowBound t (S*c) inBox.2.2.1 inBox.2.2.2
  rw [Int.cast_mul] at hp hq
  unfold p q at k
  apply (mul_le_mul_iff_right₀ (mul_pos p0 q0)).mp
  linarith only [k,mul_le_mul_of_nonneg_right hp q0.le,mul_le_mul_of_nonneg_right hq p0.le]

end V13.Arc
#print axioms V13.Arc.edgeCase
#print axioms V13.Arc.lowBound
#print axioms V13.Arc.boxMin
