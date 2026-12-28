import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebra for projected uniform pyramids. The geometric passage to these
finite moment identities and the classification are given in the note.
-/
namespace Outline
noncomputable section

/-- The fan is anchored at one end of a unit side. A is accumulated
doubled area, h is the last height, M is three times the doubled first
moment. From the second triangle onwards the new height is strictly
below the accumulated doubled area. -/
inductive Prefix : ℕ → ℝ → ℝ → ℝ → Prop
| one (a : ℝ) (ha : 0 < a) : Prefix 1 a a (a*a)
| more {n : ℕ} {A h M : ℝ} (p : Prefix n A h M)
    (b t : ℝ) (hb : 0 < b) (ht : t < A+b) :
    Prefix (n+1) (A+b) t (M+b*(h+t))

theorem fan_bound {n : ℕ} {A h M : ℝ} (p : Prefix n A h M) :
    0 < A ∧ h ≤ A ∧ M ≤ A^2 ∧ (2 ≤ n → M < A^2) := by
  induction p with
  | one a ha => exact ⟨ha,le_rfl,by linarith,fun ht => by omega⟩
  | @more n A h M _ b t hb ht ih =>
    have hsum : h+t < 2*A+b := by linarith only [ih.2.1,ht]
    have hl : M+b*(h+t) < (A+b)^2 := by
      linarith only [ih.2.2.1,mul_lt_mul_of_pos_left hsum hb]
    exact ⟨add_pos ih.1 hb,ht.le,hl.le,fun _ => hl⟩

/-- R is the part beyond the line x+y=1, whose other side is the
unit right triangle. r, q, k are means of x+y on R, Q, K. -/
theorem front_bound {A M r q k : ℝ} (ha : 0 < A) (hM : M ≤ A^2)
    (hr : 3*A*(r-1) = M) (hq : 3*(1+A)*q = 2+3*A*r) (hk : k ≤ r) :
    3*(k-q) ≤ 1 ∧ (M < A^2 ∨ k < r → 3*(k-q) < 1) := by
  have h : 3*r ≤ 3+A := by
    by_contra! hn
    linarith only [hr,hM,mul_lt_mul_of_pos_left hn ha]
  have h' : 3*(r-q) ≤ 1 := by
    by_contra! hn
    linarith only [hq,h,mul_lt_mul_of_pos_left hn (show 0 < 1+A by linarith)]
  refine ⟨by linarith,?_⟩
  rintro (h₁|h₂)
  · have hs : 3*r < 3+A := by
      by_contra! hn
      linarith only [hr,h₁,mul_le_mul_of_nonneg_left hn ha.le]
    by_contra! hn
    have hh : 1 ≤ 3*(r-q) := by linarith
    linarith only [hq,hs,mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+A by linarith)]
  · linarith

/-- Comparison at two slice heights. The reversed product compares
the missing slice lengths d and the retained slice lengths w. -/
theorem slices {a b ds dt ws wt : ℝ} (ha : 0 < a)
    (hd : 0 ≤ ds) (hw : 0 ≤ ws)
    (hd' : a*dt ≤ b*ds) (hw' : b*ws ≤ a*wt) :
    dt*ws ≤ ds*wt ∧
    (dt*ws = ds*wt → 0 < ds → 0 < ws → a*dt = b*ds ∧ b*ws = a*wt) := by
  have h₁ := mul_le_mul_of_nonneg_right hd' hw
  have h₂ := mul_le_mul_of_nonneg_left hw' hd
  refine ⟨?_,?_⟩
  · by_contra! hn
    linarith only [h₁,h₂,mul_lt_mul_of_pos_left hn ha]
  intro he hs hw₁
  have h₃ := congrArg (fun z : ℝ => a*z) he
  constructor
  · apply le_antisymm hd'
    by_contra! hn
    linarith only [h₂,h₃,mul_lt_mul_of_pos_right hn hw₁]
  · apply le_antisymm hw'
    by_contra! hn
    linarith only [h₁,h₃,mul_lt_mul_of_pos_left hn hs]

/-- Geometric hypotheses in the adjacent case. hP and hQ are
heights over the unit side, S is doubled area on the far side, D is
three times the depth of its centroid and X is the first coordinate
of the reference point 3g-a-b. P and Q share the target
projected centroid with scaled coordinates U,V after translation.
The determinant inequality excludes collinearity in the triangular case. -/
theorem adjacent {S D X x y hP hQ U V : ℝ}
    (hs : 0 < S) (hp : 0 < hP)
    (different : x ≠ y ∨ hP ≠ hQ)
    (side : D < S ∨ (D = S ∧ (x-X)*(S+hQ) ≠ (y-X)*(S+hP)))
    (p₁ : (S+hP)*U = (S+hP)*y+hP*(x-X))
    (p₂ : (S+hP)*V = (S+hP)*hQ+hP*(hP+D))
    (q₁ : (S+hQ)*U = (S+hQ)*x+hQ*(y-X))
    (q₂ : (S+hQ)*V = (S+hQ)*hP+hQ*(hQ+D)) :
    False := by
  have h₁ : S*((x-X)*(S+hQ)-(y-X)*(S+hP)) = 0 := by
    linarith only [congrArg (fun z : ℝ => (S+hQ)*z) p₁,
      congrArg (fun z : ℝ => (S+hP)*z) q₁]
  have h₂ : S*((S-D)*(hP-hQ)) = 0 := by
    linarith only [congrArg (fun z : ℝ => (S+hQ)*z) p₂,
      congrArg (fun z : ℝ => (S+hP)*z) q₂]
  have ex := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hs.ne')
  rcases side with hd|⟨_,hd⟩
  · have eh : hP = hQ := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp h₂).resolve_left hs.ne')).resolve_left (sub_pos.mpr hd).ne')
    subst hQ
    have ef : (x-y)*(S+hP) = 0 := by linarith only [ex]
    have e := sub_eq_zero.mp ((mul_eq_zero.mp ef).resolve_right (add_pos hs hp).ne')
    exact different.elim (fun h => h e) (fun h => h rfl)
  · exact hd ex

end
#print axioms fan_bound
#print axioms front_bound
#print axioms slices
#print axioms adjacent
end Outline
