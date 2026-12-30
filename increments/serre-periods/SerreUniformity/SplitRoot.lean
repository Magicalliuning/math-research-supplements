import SerreUniformity.CollisionNorm
import SerreUniformity.PrincipalBySplit
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# From modular collisions to principal representations

For a prime away from twice the leading coefficient, every root of the
order norm modulo that prime produces a degree-prime neighbour of the
same discriminant. If each such neighbour is in the original modular
orbit, the norm obstruction follows without a class-group computation.
-/
open UpperHalfPlane
open scoped MatrixGroups
namespace SerreUniformity

theorem transport_norm {a b c x y : ℤ} {d : ℕ} (hd : b ^ 2 - 4 * a * c = -(d : ℤ))
    (hm : d % 4 = 0 ∨ d % 4 = 3) :
    orderNorm (d % 2 : ℕ) ((d + d % 2) / 4 : ℕ) (x + b / 2 * y) y =
      orderNorm b (a * c) x y := by
  have hb : b ^ 2 % 2 = b % 2 := by
    rw [sq, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one b with e|e <;> rw [e] <;> decide
  rw [mul_assoc] at hd
  have he : 2 * (b / 2) + ((d % 2 : ℕ) : ℤ) = b := by omega
  apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
  have h := order_identity hm (x + b / 2 * y) y
  rw [show 2 * (x + b / 2 * y) + ((d % 2 : ℕ) : ℤ) * y = 2 * x + b * y by
    linear_combination y * he] at h
  rw [h]
  unfold orderNorm
  linear_combination y ^ 2 * hd

theorem find_neighbor {a b c : ℤ} {d : ℕ} (hd : b ^ 2 - 4 * a * c = -(d : ℤ))
    (hm : d % 4 = 0 ∨ d % 4 = 3) (l : ℕ) (hl : l.Prime) (ha : ¬ (l : ℤ) ∣ 2 * a)
    (x y : ℤ) (hy : ¬ (l : ℤ) ∣ y)
    (hn : (l : ℤ) ∣ orderNorm (d % 2 : ℕ) ((d + d % 2) / 4 : ℕ) x y) :
    ∃ k : ℤ, (l : ℤ) ∣ a * k ^ 2 - b * k + c := by
  letI : Fact l.Prime := ⟨hl⟩
  let t : ℤ := (d % 2 : ℕ)
  have ha' : 2 * (a : ZMod l) ≠ 0 := by
    have h := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) l).mp ha
    simpa using h
  have hy' : (y : ZMod l) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd y l).mp hy
  let z : ZMod l := ((b : ZMod l) * y + (2 * (x : ZMod l) + t * (y : ZMod l))) /
    (2 * (a : ZMod l) * y)
  let k : ℤ := z.val
  have hk : (k : ZMod l) = z := by simp [k]
  have he : (2 * (a : ZMod l) * k - b) * y = 2 * (x : ZMod l) + t * (y : ZMod l) := by
    have e := div_mul_cancel₀ ((b : ZMod l) * y + (2 * (x : ZMod l) + t * (y : ZMod l)))
      (mul_ne_zero ha' hy')
    rw [hk]
    dsimp [z]
    linear_combination e
  have heq : 4 * (a : ℤ) * (a * k ^ 2 - b * k + c) * y ^ 2 =
      ((2 * a * k - b) * y) ^ 2 + (d : ℤ) * y ^ 2 := by
    linear_combination -y ^ 2 * hd
  have hmod : ((4 * a * (a * k ^ 2 - b * k + c) * y ^ 2 : ℤ) : ZMod l) = 0 := by
    rw [heq]
    have hnorm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hn
    have ho := congrArg (Int.cast : ℤ → ZMod l) (order_identity hm x y)
    rw [Int.cast_mul, hnorm, mul_zero] at ho
    change 0 = (((2 * x + t * y) ^ 2 + (d : ℤ) * y ^ 2 : ℤ) : ZMod l) at ho
    push_cast at ho ⊢
    rw [he]
    exact ho.symm
  have h4a : 4 * (a : ZMod l) ≠ 0 := by
    rw [show 4 * (a : ZMod l) = 2 * (2 * a) by ring]
    exact mul_ne_zero (left_ne_zero_of_mul ha') ha'
  refine ⟨k, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp ?_⟩
  push_cast at hmod ⊢
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmod).resolve_right (pow_ne_zero _ hy'))).resolve_left h4a


/-- An eventual collision statement, restricted to neighbours preserving
the original form discriminant. -/
def EventualCollisions (τ : ℍ) (a b c : ℤ) : Prop :=
  ∃ B : ℕ, ∀ l : ℕ, l.Prime → B < l →
    ∀ k : ℤ, (l : ℤ) ∣ a * k ^ 2 - b * k + c →
    ∃ g : SL(2, ℤ), (l : ℂ) * (↑(g • τ) : ℂ) = (τ : ℂ) + k

theorem large_norms_of_collisions {τ : ℍ} {a b c : ℤ} {d : ℕ}
    (ha : 0 < a) (hp : Int.gcd a (Int.gcd b c) = 1)
    (h : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    (hd : b ^ 2 - 4 * a * c = -(d : ℤ)) (hm : d % 4 = 0 ∨ d % 4 = 3)
    (hc : EventualCollisions τ a b c) : LargeSplitNorms d := by
  obtain ⟨B, hc⟩ := hc
  refine ⟨max B (2 * a).toNat, ?_⟩
  intro l hl hbig hroot
  obtain ⟨x, y, hy, hn⟩ := hroot
  have hl2 : ¬ (l : ℤ) ∣ 2 * a := by
    intro hle
    have := Int.le_of_dvd (by omega : 0 < 2 * a) hle
    omega
  obtain ⟨k, hk⟩ := find_neighbor hd hm l hl hl2 x y hy hn
  obtain ⟨g, hg⟩ := hc l hl (by omega) k hk
  have he : ((l : ℤ) : ℂ) * (↑(g • τ) : ℂ) = (τ : ℂ) + k := by simpa using hg
  obtain ⟨u, v, hu⟩ := norm_of_collision ha hp h k (l : ℤ) g he
  exact ⟨_, v, (transport_norm (x := u) (y := v) hd hm).trans hu⟩

#print axioms large_norms_of_collisions
end SerreUniformity
