import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Slice54

variable {K : Type} [Field K]

theorem different_phases (x y a b : K) (h : a ≠ b)
    (h₁ : x = a*y) (h₂ : x = b*y) : x = 0 ∧ y = 0 := by
  have h₃ : (a-b)*y = 0 := by rw [sub_mul, ← h₁, ← h₂, sub_self]
  have hy := (mul_eq_zero.mp h₃).resolve_left (sub_ne_zero.mpr h)
  simp [hy, h₁]

theorem recover_root_coefficient (p r s w : K) (h : p*r = 1+s*w) :
    (p*r)^2-1-s^2*w^2=2*s*w := by rw [h]; ring

theorem row_intersection (d n : ℕ) (hn : n % 2 = 1) (h1 : 2*d+1 ≤ n)
    (h2 : 2*d+1 ≠ n) : 2*d+3 ≤ n := by omega

theorem odd_square_period {X : Type} (T : X → X) (x : X) (k : ℕ)
    (h : T (T x) = x) (hp : T^[2*k+1] x = x) : T x = x := by
  have help : ∀ i : ℕ, T^[2*i] x = x := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply,
        Function.iterate_one, h, ih]
  rw [Function.iterate_succ_apply', help k] at hp
  exact hp

theorem non_direct (s D c t : ℕ) (hc : c ≤ 12) (hd : 9 ≤ D)
    (hk : 2*D ≤ c+s) (ht : t + D ≤ 25+s) (h : 4*s ≤ t+1) : False := by omega

theorem direct (s D c t : ℕ) (hc : c ≤ 12) (hd : D = 8)
    (hk : 2*D ≤ c+s) (ht : t + D ≤ 25+s) (h : 7*s ≤ t+3) : False := by omega

theorem positive_count (d r : ℕ) (hd : d ≤ 7) (hr : r + 2*d = 48) : 34 ≤ r := by omega

#print axioms different_phases
#print axioms recover_root_coefficient
#print axioms row_intersection
#print axioms odd_square_period
#print axioms non_direct
#print axioms direct
#print axioms positive_count
end Slice54
