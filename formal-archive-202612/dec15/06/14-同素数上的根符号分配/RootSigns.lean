import Mathlib

/-! Local sign bookkeeping. No subspace or number field theorems are assumed here. -/
namespace A402459.RootSigns

theorem signOrder (a b l δ u v : ℕ) (h : a > b+l+2*δ)
    (hxy : a ≤ u+v+b+l) (hmin : min u v ≤ δ) :
    (u ≤ δ ∧ v > δ ∧ a ≤ v+b+l+δ) ∨
    (v ≤ δ ∧ u > δ ∧ a ≤ u+b+l+δ) := by omega

theorem clippedLoss (a b l δ : ℕ) (h : a ≤ b+l+2*δ) :
    a ≤ min a b + l + 2*min a δ := by omega

theorem factors (x y c u R J : ℤ) (hJ : R*J = 2*(y+x)) :
    c*R*J-4*u = 2*(c*x-u)+2*(c*y-u) ∧
    c*(y-x)+2*u = (c*y+u)-(c*x-u) ∧
    c^2*x*y-u^2 = c*x*(c*y-u)+u*(c*x-u) := by
  rw [mul_assoc c R J, hJ]
  constructor
  · ring
  constructor <;> ring

theorem splitCost (a b c d q : ℝ) (hq : 0 < q) (hs : a+b+c+d = q) :
    q/8 + (a^2+b^2+c^2+d^2)/(2*q) =
      q/4 + ((a-q/4)^2+(b-q/4)^2+(c-q/4)^2+(d-q/4)^2)/(2*q) := by
  field_simp
  rw [← hs]
  ring

theorem splitForced (a b c d q : ℝ) (hq : 0 < q) (hs : a+b+c+d = q)
    (h : q/8 + (a^2+b^2+c^2+d^2)/(2*q) ≤ q/4) :
    a = q/4 ∧ b = q/4 ∧ c = q/4 ∧ d = q/4 := by
  rw [splitCost a b c d q hq hs, add_le_iff_nonpos_right,
    div_le_iff₀ (by positivity : (0 : ℝ) < 2*q), zero_mul] at h
  have z := sq_nonneg (a-q/4)
  have z' := sq_nonneg (b-q/4)
  have z'' := sq_nonneg (c-q/4)
  have z''' := sq_nonneg (d-q/4)
  have e : (a-q/4)^2 = 0 := by linarith
  have f : (b-q/4)^2 = 0 := by linarith
  have g : (c-q/4)^2 = 0 := by linarith
  have i : (d-q/4)^2 = 0 := by linarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp e), sub_eq_zero.mp (sq_eq_zero_iff.mp f),
    sub_eq_zero.mp (sq_eq_zero_iff.mp g), sub_eq_zero.mp (sq_eq_zero_iff.mp i)⟩

#print axioms signOrder
#print axioms clippedLoss
#print axioms factors
#print axioms splitCost
#print axioms splitForced
end A402459.RootSigns
