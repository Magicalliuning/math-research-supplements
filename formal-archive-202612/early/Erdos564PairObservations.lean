import Mathlib.Tactic

namespace Erdos564PairObservations

variable {K : Type*} [Field K]

def observation (a u v : K) : K := u + a * v

theorem recover_last (a b c u v w : K) (h : b + a*c ≠ 0) :
    (observation b u w - observation a u v + a*observation c v w) /
      (b+a*c) = w := by
  apply (div_eq_iff h).2
  unfold observation
  ring

theorem triangle_injective (a b c : K) (h : b+a*c ≠ 0)
    (u v w x y z : K)
    (h₁ : observation a u v = observation a x y)
    (h₂ : observation b u w = observation b x z)
    (h₃ : observation c v w = observation c y z) :
    u = x ∧ v = y ∧ w = z := by
  have hw : w = z := by
    calc
      w = _ := (recover_last a b c u v w h).symm
      _ = _ := by rw [h₁, h₂, h₃]
      _ = z := recover_last a b c x y z h
  subst z
  unfold observation at h₁ h₂ h₃
  have hv : v = y := add_right_cancel h₃
  subst y
  exact ⟨add_right_cancel h₁, rfl, rfl⟩

/-- A sum of nonzero squares cannot vanish when -1 has no square root. -/
theorem triangle_pivot (r s t : K) (ht : t ≠ 0)
    (noRoot : ∀ x : K, x^2 ≠ -1) :
    t^2 + r^2*s^2 ≠ 0 := by
  intro hz
  apply noRoot (r*s/t)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 ht)).2
  linear_combination hz

/-- Two rows and two columns, with the four observed sums equal.
    Outside the singular coefficient relation the four inputs agree. -/
theorem rectangle_injective (a b c d : K) (h : a*d - b*c ≠ 0)
    (u v w z u' v' w' z' : K)
    (h₁ : observation a u w = observation a u' w')
    (h₂ : observation b u z = observation b u' z')
    (h₃ : observation c v w = observation c v' w')
    (h₄ : observation d v z = observation d v' z') :
    u = u' ∧ v = v' ∧ w = w' ∧ z = z' := by
  unfold observation at h₁ h₂ h₃ h₄
  have hw : (a*d-b*c)*(w-w') = 0 := by
    linear_combination d*h₁ - d*h₂ - b*h₃ + b*h₄
  have hz : (a*d-b*c)*(z-z') = 0 := by
    linear_combination c*h₁ - c*h₂ - a*h₃ + a*h₄
  have ew : w = w' := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left h)
  have ez : z = z' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h)
  subst w'
  subst z'
  exact ⟨add_right_cancel h₁, add_right_cancel h₃, rfl, rfl⟩

#print axioms triangle_injective
#print axioms triangle_pivot
#print axioms rectangle_injective
end Erdos564PairObservations
