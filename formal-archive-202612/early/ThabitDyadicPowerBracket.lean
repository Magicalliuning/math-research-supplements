import Mathlib.Tactic

/-! Short integer certificates for relative comparisons between powers of two
and three. Multiplication and interval rounding use bounded-size mantissas. -/
namespace ThabitDyadicPowerBracket
abbrev M : ℕ := 2^80

def Bounds (e a l u : ℕ) : Prop := l*2^a ≤ M*3^e ∧ M*3^e ≤ u*2^a

theorem start : Bounds 0 0 M M := by simp [Bounds]

theorem step {e a l u b s L U : ℕ} (h : Bounds e a l u)
    (low : L*(M*2^s) ≤ l^2*3^b) (high : u^2*3^b ≤ U*(M*2^s)) :
    Bounds (2*e+b) (2*a+s) L U := by
  have rawL := Nat.pow_le_pow_left h.1 2
  have rawU := Nat.pow_le_pow_left h.2 2
  have Mpos : 0 < M := by decide
  constructor
  · apply Nat.le_of_mul_le_mul_left _ Mpos
    calc M*(L*2^(2*a+s)) = (L*(M*2^s))*(2^a)^2 := by rw [pow_add,Nat.mul_comm 2 a,pow_mul]; ring
         _ ≤ (l^2*3^b)*(2^a)^2 := Nat.mul_le_mul_right _ low
         _ = (l*2^a)^2*3^b := by ring
         _ ≤ (M*3^e)^2*3^b := Nat.mul_le_mul_right _ rawL
         _ = M*(M*3^(2*e+b)) := by rw [pow_add,Nat.mul_comm 2 e,pow_mul]; ring
  · apply Nat.le_of_mul_le_mul_left _ Mpos
    calc M*(M*3^(2*e+b)) = (M*3^e)^2*3^b := by rw [pow_add,Nat.mul_comm 2 e,pow_mul]; ring
         _ ≤ (u*2^a)^2*3^b := Nat.mul_le_mul_right _ rawU
         _ = (u^2*3^b)*(2^a)^2 := by ring
         _ ≤ (U*(M*2^s))*(2^a)^2 := Nat.mul_le_mul_right _ high
         _ = M*(U*2^(2*a+s)) := by rw [pow_add,Nat.mul_comm 2 a,pow_mul]; ring

theorem lower {e a l u k j : ℕ} (h : Bounds e a l u) (edge : M*k ≤ j*l) : k*2^a ≤ j*3^e := by
  have t := (Nat.mul_le_mul_right (2^a) edge).trans (show (j*l)*2^a ≤ j*(M*3^e) by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left j h.1)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M by decide)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using t

theorem upper {e a l u : ℕ} (h : Bounds e a l u) (edge : u ≤ M) : 3^e ≤ 2^a :=
  Nat.le_of_mul_le_mul_left (h.2.trans (Nat.mul_le_mul_right _ edge)) (by decide : 0 < M)

#print axioms step
end ThabitDyadicPowerBracket
