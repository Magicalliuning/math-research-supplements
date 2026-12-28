import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform algebraic central region for the plane lens, including a=0.
The radius check is a single polynomial inequality on each parameter bin. -/
namespace QuadraticLens.Planar
noncomputable section

def mid (a : ℝ) := (2 + a) / 5

/-- Half-width at centred height x. The constant lower parabola a=0
does not bound the half-width, including at the flat endpoint. -/
structure Width (a x u : ℝ) : Prop where
  pos : 0 ≤ u
  small : u ≤ 1
  left : a*u^2 ≤ mid a + x
  right : (1-a)*u^2 ≤ mid (1-a) - x
  active : (0 < a ∧ a*u^2 = mid a + x) ∨ (1-a)*u^2 = mid (1-a) - x

def Core (a R : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1/2 ∧ 3/8 ≤ R ∧ R ≤ 2/5 ∧ mid (1-a) ≤ 4*(1-a)*(1-2*R)

theorem core_ranges {a R : ℝ} (h : 0 ≤ a)
    (H : (a ≤ 33/100 ∧ R = 2/5) ∨ (a ≤ 2/5 ∧ R = 39/100) ∨
      (a ≤ 46/100 ∧ R = 38/100) ∨ (a ≤ 1/2 ∧ R = 3/8)) : Core a R := by
  rcases H with ⟨h₁,rfl⟩|⟨h₁,rfl⟩|⟨h₁,rfl⟩|⟨h₁,rfl⟩ <;>
    unfold Core mid <;> refine ⟨h, by linarith, by norm_num, by norm_num, by linarith⟩

theorem width_lower {a x R u : ℝ} (h : Core a R) (hx : |x| ≤ R)
    (hu : Width a x u) : 2/5 ≤ u := by
  obtain ⟨_,ha,_,hr,_⟩ := h
  obtain ⟨l,r⟩ := abs_le.mp hx
  have hh : (1:ℝ)/5 ≤ u^2 := by
    rcases hu.active with ⟨hp,he⟩|he
    · apply le_of_mul_le_mul_left _ hp
      unfold mid at he
      linarith
    · apply le_of_mul_le_mul_left _ (show 0 < 1-a by linarith)
      unfold mid at he
      linarith
  nlinarith only [hu.pos,hh]

private theorem cross {a x y R u v : ℝ} (h : Core a R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : (1-a)*u^2 = mid (1-a)-x)
    (ha : 0 < a) (hv' : a*v^2 = mid a + y) :
    2*mid (1-a)-mid a ≤ 2*(1-a)*u^2+(1-2*a)*v^2+2*(1-a)*u*v := by
  obtain ⟨_,ha',_,hr,hq⟩ := h
  have hb : 0 < 1-a := by linarith
  have hd : 0 ≤ 2/5-R := by linarith
  obtain ⟨_,hx'⟩ := abs_le.mp hx
  obtain ⟨hy',_⟩ := abs_le.mp hy
  unfold mid at hu' hv' hq ⊢
  have U : (1-a)/5+(2/5-R) ≤ (1-a)*u^2 := by linarith
  have V : a/5+(2/5-R) ≤ a*v^2 := by linarith
  have V' : 1-2*R ≤ v^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [V,mul_nonneg hd (show 0 ≤ 1-2*a by linarith)]
  have Q : 1-2*R ≤ u*v := by
    have he : a*(1-a)*(1-2*R)^2 ≤ a*(1-a)*(u*v)^2 := by
      calc
        _ ≤ ((1-a)/5+(2/5-R))*(a/5+(2/5-R)) := by
          have H := mul_nonneg (mul_nonneg hd (show 0 ≤ 1/5 + (2/5-R) by linarith))
            (sq_nonneg (1-2*a))
          linarith only [H]
        _ ≤ (1-a)*u^2*(a*v^2) :=
          mul_le_mul U V (by linarith) (by positivity)
        _ = _ := by ring
    have H := le_of_mul_le_mul_left he (mul_pos ha hb)
    nlinarith only [H,hr,mul_nonneg hu hv]
  have H := mul_le_mul_of_nonneg_left V' (show 0 ≤ 1-2*a by linarith)
  have H' := mul_le_mul_of_nonneg_left Q hb.le
  linarith only [H,H',U,hq]

theorem central_side {a R x y z u v w : ℝ} (h : Core a R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) (hs : x+y+z = 0)
    (hu : Width a x u) (hv : Width a y v) (hw : Width a z w) :
    w ≤ u + v := by
  have hb : 0 < 1-a := by linarith [h.2.1]
  have hr := h.2.2.2.1
  have hu' := width_lower h hx hu
  have hv' := width_lower h hy hv
  have huv : 4/25 ≤ u*v := by nlinarith only [hu',hv']
  have right := hw.right
  have enough (q : w^2 ≤ (u+v)^2) : w ≤ u+v := by nlinarith only [q,hu.pos,hv.pos]
  apply enough
  rcases hu.active with ⟨ha,he⟩|he <;> rcases hv.active with ⟨ha',hf⟩|hf
  · have H : 1 ≤ (u+v)^2 := by
      apply le_of_mul_le_mul_left _ ha
      unfold mid at he hf
      linarith [mul_le_mul_of_nonneg_left huv ha.le, h.2.1, (abs_le.mp hz).2]
    nlinarith only [hw.pos,hw.small,H]
  · apply le_of_mul_le_mul_left _ hb
    have hh := cross h hy hx hv.pos hu.pos hf ha he
    linarith only [hh,right,he,hf,hs]
  · apply le_of_mul_le_mul_left _ hb
    have hh := cross h hx hy hu.pos hv.pos he ha' hf
    linarith only [hh,right,he,hf,hs]
  · have H : 1 ≤ (u+v)^2 := by
      apply le_of_mul_le_mul_left _ hb
      unfold mid at he hf
      linarith [mul_le_mul_of_nonneg_left huv hb.le, h.1, (abs_le.mp hz).1]
    nlinarith only [hw.pos,hw.small,H]

def Tri (u v w : ℝ) := u ≤ v+w ∧ v ≤ w+u ∧ w ≤ u+v

theorem central_triangle {a R x y z u v w : ℝ} (h : Core a R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) (hs : x+y+z = 0)
    (hu : Width a x u) (hv : Width a y v) (hw : Width a z w) :
    Tri u v w :=
  ⟨central_side h hy hz hx (by linarith) hv hw hu,
   central_side h hz hx hy (by linarith) hw hu hv,
   central_side h hx hy hz hs hu hv hw⟩

#print axioms core_ranges
#print axioms central_triangle

end
end QuadraticLens.Planar
