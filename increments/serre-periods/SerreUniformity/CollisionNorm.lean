import SerreUniformity.NormDescent
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Data.Int.GCD

/-!
# A modular collision gives a norm in the order

Suppose the degree-l neighbour (τ+k)/l belongs to the SL₂(ℤ)-orbit
of τ. Uniqueness of a primitive equation for τ turns the determinant
identity into a representation of l by the principal norm.
-/
open UpperHalfPlane
open scoped MatrixGroups
namespace SerreUniformity

theorem primitive_proportional {τ : ℍ} {a b c u v w : ℤ}
    (ha : 0 < a) (hp : Int.gcd a (Int.gcd b c) = 1)
    (h : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    (h' : (u : ℂ) * (τ : ℂ) ^ 2 + (v : ℂ) * (τ : ℂ) + w = 0) :
    ∃ m : ℤ, u = a * m ∧ v = b * m ∧ w = c * m := by
  have e : ((a * v - b * u : ℤ) : ℂ) * τ + ((a * w - c * u : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * h' - (u : ℂ) * h
  have e₁ : a * v - b * u = 0 := by
    have him := congrArg Complex.im e
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
      Complex.zero_im, zero_mul, add_zero] at him
    exact_mod_cast (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
  rw [e₁, Int.cast_zero, zero_mul, zero_add] at e
  have e₂ : a * w - c * u = 0 := by exact_mod_cast e
  have hb : a ∣ b * u := ⟨v, (sub_eq_zero.mp e₁).symm⟩
  have hc : a ∣ c * u := ⟨w, (sub_eq_zero.mp e₂).symm⟩
  have hbc : a ∣ (Int.gcd b c : ℤ) * u := by
    rw [Int.gcd_eq_gcd_ab]
    rw [add_mul, mul_right_comm b, mul_right_comm c]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hc _)
  have hu : a ∣ u := by
    have hg : a ∣ (Int.gcd a (Int.gcd b c) : ℤ) * u := by
      rw [Int.gcd_eq_gcd_ab, add_mul, mul_right_comm (Int.gcd b c : ℤ)]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hbc _)
    simpa [hp] using hg
  obtain ⟨m, hm⟩ := hu
  rw [hm] at e₁ e₂
  refine ⟨m, hm, mul_left_cancel₀ ha.ne' ?_, mul_left_cancel₀ ha.ne' ?_⟩
  · linear_combination e₁
  · linear_combination e₂

theorem norm_of_fixed_matrix {τ : ℍ} {a b c A B C D : ℤ}
    (ha : 0 < a) (hp : Int.gcd a (Int.gcd b c) = 1)
    (h : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    (he : (A : ℂ) * τ + B = (τ : ℂ) * ((C : ℂ) * τ + D)) :
    ∃ x y : ℤ, orderNorm b (a * c) x y = A * D - B * C := by
  have hh : (C : ℂ) * (τ : ℂ) ^ 2 + ((D - A : ℤ) : ℂ) * τ + ((-B : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination -he
  obtain ⟨m, hC, hD, hB⟩ := primitive_proportional ha hp h hh
  refine ⟨A, m, ?_⟩
  unfold orderNorm
  rw [hC]
  linear_combination -A * hD - (a * m) * hB

theorem norm_of_collision {τ : ℍ} {a b c : ℤ} (ha : 0 < a)
    (hp : Int.gcd a (Int.gcd b c) = 1)
    (h : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    (k l : ℤ) (g : SL(2, ℤ)) (hg : (l : ℂ) * (↑(g • τ) : ℂ) = (τ : ℂ) + k) :
    ∃ x y : ℤ, orderNorm b (a * c) x y = l := by
  let A := l * g 0 0 - k * g 1 0
  let B := l * g 0 1 - k * g 1 1
  have hdet : A * g 1 1 - B * g 1 0 = l := by
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.det_coe
    unfold A B
    linear_combination l * hd
  have den : (g 1 0 : ℂ) * (τ : ℂ) + g 1 1 ≠ 0 := by
    simpa [ModularGroup.denom_apply] using denom_ne_zero g τ
  rw [coe_specialLinearGroup_apply] at hg
  simp at hg
  rw [← mul_div_assoc, div_eq_iff den] at hg
  have he : (A : ℂ) * τ + B = (τ : ℂ) * ((g 1 0 : ℂ) * τ + g 1 1) := by
    unfold A B
    push_cast
    linear_combination hg
  obtain ⟨x, y, hn⟩ := norm_of_fixed_matrix ha hp h he
  exact ⟨x, y, hn.trans hdet⟩

#print axioms norm_of_collision
end SerreUniformity
