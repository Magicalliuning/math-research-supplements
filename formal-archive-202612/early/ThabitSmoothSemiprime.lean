import ThabitRoughSmoothWindow
import ThabitSmoothSupport

/-! A semiprime among the three entries necessarily contributes a prime above
three to the divisor sum, without an upper bound on its exponent. -/
namespace ThabitSmoothSemiprime
open ArithmeticFunction
open ThabitSmoothDivisorSums (Smooth)

private theorem exceptional {a e p : ℕ} (coef : a=3 ∨ a=9) (he : 0 < e)
    (pr : p.Prime) (dv : p ∣ a*2^e-1) (sm : Smooth (p+1)) : 3 ∣ p+1 ∨ p=7 := by
  obtain ⟨u,v,eq⟩ := ThabitRoughSmoothWindow.shape (Nat.succ_pos p) sm
  cases v with
  | zero => exact Or.inr ((ThabitSevenCost.entry coef he p pr dv).2 u (by simpa using eq))
  | succ v =>
    apply Or.inl
    change 3 ∣ p.succ
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero v)) _

private theorem seven_cofactor {a e q : ℕ} (coef : a=3 ∨ a=9) (he : 3 ≤ e)
    (fac : a*2^e-1=7*q) (sm : Smooth (q+1)) : False := by
  have high := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he
  have pos := Nat.two_pow_pos e
  rcases coef with rfl|rfl
  · have dvd : 2^3-1 ∣ 3^1*2^e-1 := by simp [fac]
    exact (by decide : ¬3 ∣ 1) ((ThabitMersenneDivisors.iff_dvd (by decide : 2 ≤ 3) 1 e).mp dvd).2
  · have sum : 7*(q+1)=9*2^e+6 := by omega
    have four : 4 ∣ 2^e := Nat.pow_dvd_pow 2 (show 2 ≤ e by omega)
    obtain ⟨u,v,eq⟩ := ThabitRoughSmoothWindow.shape (Nat.succ_pos q) sm
    have u1 : u ≤ 1 := by
      by_contra! big
      have d := (Nat.pow_dvd_pow 2 (show 2 ≤ u by omega)).trans (dvd_mul_right (2^u) (3^v))
      rw [←eq] at d
      omega
    have v1 : v ≤ 1 := by
      by_contra! big
      have d := (Nat.pow_dvd_pow 3 (show 2 ≤ v by omega)).trans (dvd_mul_left (3^v) (2^u))
      rw [←eq] at d
      omega
    have cap := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) u1) (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) v1)
    omega

theorem nonsmooth {a e p q : ℕ} (coef : a=3 ∨ a=9) (he : 3 ≤ e)
    (pp : p.Prime) (qp : q.Prime) (fac : a*2^e-1=p*q) : ¬Smooth (sigma 1 (a*2^e-1)) := by
  intro sm
  have pos := Nat.mul_pos (by omega : 0<a) (Nat.two_pow_pos e)
  have even := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)) a
  have odd : Odd (a*2^e-1) := Nat.odd_iff.mpr (by omega)
  have dp : p ∣ a*2^e-1 := fac ▸ dvd_mul_right ..
  have dq : q ∣ a*2^e-1 := fac ▸ dvd_mul_left ..
  have f := (ThabitSmoothDivisorSums.factors odd sm).2
  rcases exceptional coef (by omega) pp dp (f p pp dp) with h|rfl
  · rcases exceptional coef (by omega) qp dq (f q qp dq) with j|rfl
    · have rem := Nat.mul_mod p q 3
      rw [show p%3=2 by omega, show q%3=2 by omega] at rem
      rcases coef with rfl|rfl <;> omega
    · exact seven_cofactor coef he (fac.trans (Nat.mul_comm ..)) (f p pp dp)
  · exact seven_cofactor coef he fac (f q qp dq)

theorem obstruction {a e p q : ℕ} (coef : a=3 ∨ a=9) (he : 3 ≤ e)
    (pp : p.Prime) (qp : q.Prime) (fac : a*2^e-1=p*q) :
    ∃ d, d.Prime ∧ 3 < d ∧ d ∣ sigma 1 (a*2^e-1) :=
  (ThabitSmoothSupport.support _).mp (nonsmooth coef he pp qp fac)

#print axioms obstruction
end ThabitSmoothSemiprime
