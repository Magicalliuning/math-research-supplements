import Threshold

namespace Wave

/- w0,w1,w2 are the diagonal masses.  The three remaining entries are
the nonnegative parts of the paired coherence contributions. -/
structure Weights (m : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  ha : a ∈ Set.Icc (0:ℝ) 1
  hb : b ∈ Set.Icc (0:ℝ) 1
  hc : c ∈ Set.Icc (0:ℝ) 1
  hd : d ∈ Set.Icc (0:ℝ) 1
  he : e ∈ Set.Icc (0:ℝ) 1
  hf : f ∈ Set.Icc (0:ℝ) 1
  total : a+b+c+d+e+f ≤ m

namespace Weights
variable {m : ℝ}
noncomputable def value (w : Weights m) (x y z : ℝ) : ℝ :=
  w.a*x^2 + w.b*y^2 + w.c*z^2 + w.d*(x*y) + w.e*(x*z) + w.f*(y*z)

theorem head {p c v : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (h : c ≤ v) :
    p*v ≤ v - c + p*c := by linarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h)]

theorem tail {p c v : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (h : v ≤ c) :
    p*v ≤ p*c := mul_le_mul_of_nonneg_left h hp.1

theorem order {x y z : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) :
    z^2 ≤ y*z ∧ y*z ≤ y^2 ∧ y*z ≤ x*z ∧ y^2 ≤ x*y ∧ x*z ≤ x*y ∧ x*y ≤ x^2 := by
  have yp := hz.trans hy
  have xp := yp.trans hx
  simp only [sq]
  exact ⟨mul_le_mul_of_nonneg_right hy hz, mul_le_mul_of_nonneg_left hy yp,
    mul_le_mul_of_nonneg_right hx hz, mul_le_mul_of_nonneg_right hx yp,
    mul_le_mul_of_nonneg_left hy xp, mul_le_mul_of_nonneg_left hx xp⟩

theorem five (w : Weights 5) {x y z : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) :
    w.value x y z ≤ x^2+y^2+x*y+x*z+y*z := by
  obtain ⟨a,b,c,d,_e,f⟩ := order hz hy hx
  unfold value
  linarith only [head w.ha (a.trans (b.trans (d.trans f))), head w.hb (a.trans b),
    tail w.hc (le_refl (z^2)), head w.hd (a.trans (b.trans d)), head w.he (a.trans c),
    head w.hf a, mul_le_mul_of_nonneg_right w.total (sq_nonneg z)]

theorem four (w : Weights 4) {x y z : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) :
    w.value x y z ≤ x^2+y^2+x*y+x*z := by
  obtain ⟨a,b,c,d,_e,f⟩ := order hz hy hx
  unfold value
  linarith only [head w.ha (b.trans (d.trans f)), head w.hb b, tail w.hc a,
    head w.hd (b.trans d), head w.he c, tail w.hf (le_refl (y*z)),
    mul_le_mul_of_nonneg_right w.total (mul_nonneg (hz.trans hy) hz)]

theorem three (w : Weights 3) {x y z : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) :
    w.value x y z ≤ x^2+x*y+max (y^2) (x*z) := by
  obtain ⟨a,b,c,d,e,f⟩ := order hz hy hx
  unfold value
  rcases le_total (y^2) (x*z) with h|h
  · rw [max_eq_right h]
    linarith only [head w.ha (d.trans f), tail w.hb (le_refl (y^2)), tail w.hc (a.trans b),
      head w.hd d, head w.he h, tail w.hf b, mul_le_mul_of_nonneg_right w.total (sq_nonneg y)]
  · rw [max_eq_left h]
    linarith only [head w.ha (e.trans f), head w.hb h, tail w.hc (a.trans c),
      head w.hd e, tail w.he (le_refl (x*z)), tail w.hf c,
      mul_le_mul_of_nonneg_right w.total (mul_nonneg (hz.trans (hy.trans hx)) hz)]
end Weights
end Wave
#print axioms Wave.Weights.three
#print axioms Wave.Weights.four
#print axioms Wave.Weights.five

