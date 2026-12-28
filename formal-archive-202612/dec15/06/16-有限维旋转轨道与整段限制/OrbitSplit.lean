import Mathlib

/-! Local algebra only. The rank and discrepancy theorems are not formalized here. -/
namespace A402459.OrbitSplit

theorem spanBudget (N p J : ℕ) (hp : p ≤ N)
    (h : 2 * J > N + p) : 2 * J + (N - p) > 2 * N := by omega

theorem noWrap (l f Q : ℕ) (h : 3 ^ l * f < Q) :
    3 ^ l * f % Q = 3 ^ l * f := Nat.mod_eq_of_lt h

theorem quadratic {F : Type*} [Field F] [CharZero F]
    (d e Q a b r : F) (ha : a ≠ 0) (hq : 2*d*e = Q)
    (hr : a*d+b*e = r) :
    d^2-(r/a)*d+(b/a)*Q/2 = 0 := by
  rw [← hr, ← hq]
  field_simp
  ring

theorem matchCoefficient {F : Type*} [Field F] (u a b t : F)
    (hu : u ≠ 0) (ha : a ≠ 0) (h : b*u = t*(a*u)) : t = b/a := by
  apply (eq_div_iff ha).mpr
  exact mul_right_cancel₀ hu (by rwa [mul_assoc, eq_comm])

theorem twoSigns {F : Type*} [Field F] (d e t : F)
    (ht : t ≠ 0) (ht' : t^2 ≠ 1)
    (h : d^2 + e^2 = (t*e)^2 + (d/t)^2) :
    d = t*e ∨ d = -(t*e) := by
  have h' : (t^2 - 1) * ((d - t*e) * (d + t*e)) = 0 := by
    field_simp at h
    linear_combination h
  have z := (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr ht')
  rcases mul_eq_zero.mp z with hd | hd
  · exact .inl (sub_eq_zero.mp hd)
  · exact .inr (eq_neg_of_add_eq_zero_left hd)

theorem zeroTrace {F : Type*} [Field F] [CharZero F] (d e t Q : F)
    (ht : t ≠ 0) (hq : 2*d*e = Q) (h : d = -(t*e)) :
    d^2 = -t*Q/2 ∧ e^2 = -Q/(2*t) := by
  rw [← hq, h]
  constructor <;> field_simp

theorem rotateRoots {R : Type*} [CommRing R] (x y a b : R) :
    (b-a)*(y-x)+(b+a)*(y+x)=2*(a*x+b*y) := by ring

#print axioms spanBudget
#print axioms noWrap
#print axioms quadratic
#print axioms matchCoefficient
#print axioms twoSigns
#print axioms zeroTrace
#print axioms rotateRoots
end A402459.OrbitSplit
