import ThabitQuantitativeCriterion

/-! A closed elementary exponent threshold for the loss in the divisor sum of a failed triple. -/
namespace ThabitLogarithmicLoss
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)
open ArithmeticFunction

private theorem scale_width (H : ℕ) : ThabitQuantitativeCriterion.scale H ≤ 2^(4*H+25) := by
  let Y := 2^H
  have pos : 1 ≤ Y := Nat.two_pow_pos _
  have Y2 : 0 < Y^2 := pow_pos (show 0 < Y by omega) 2
  have Y4 : 0 < Y^4 := pow_pos (show 0 < Y by omega) 4
  have Y3le : Y^3 ≤ Y^4 := Nat.pow_le_pow_right pos (by decide)
  have Wle : H+5 ≤ 5*Y := by have h : H < Y := Nat.lt_two_pow_self; omega
  have lin : 16*(9*Y)+1 ≤ 145*Y := by omega
  have base := Nat.mul_le_mul_left (4*(9*Y)) lin
  have square := Nat.pow_le_pow_left base 2
  have w1 := Nat.mul_le_mul (show 9*Y*(Y*32)+1 ≤ 289*Y^2 by nlinarith only [Y2]) Wle
  have first : (9*Y*(Y*32)+1)*(H+5)+1 ≤ 33554432*Y^4 := by nlinarith only [w1,Y3le,Y4]
  have second : (4*(9*Y)*(16*(9*Y)+1))^2+1 ≤ 33554432*Y^4 := by nlinarith only [square,Y4]
  have pow : (2:ℕ)^(4*H+25)=33554432*Y^4 := by rw [pow_add,show 4*H=H*4 by omega,pow_mul]; dsimp [Y]; ring
  rw [pow]; change max ((9*Y*2^(H+5)+1)*(H+5)) ((4*(9*Y)*(16*(9*Y)+1))^2)+1 ≤ _
  rw [pow_add]; change max ((9*Y*(Y*32)+1)*(H+5)) ((4*(9*Y)*(16*(9*Y)+1))^2)+1 ≤ _
  omega

/-- Beyond `(4H+25) 2^(H+5)`, missing any prime costs more than `H` powers of two. -/
theorem threshold {n H : ℕ} (hn : (4*H+25)*2^(H+5) < n) :
    Triple n ↔ 4*n-2 ≤ padicValNat 2 (sigma 1 (product n))+H := by
  have small : 4*H+25 ≤ (4*H+25)*2^(H+5) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  exact ThabitQuantitativeCriterion.triple (by omega) (by omega) (scale_width H) hn

#print axioms threshold
end ThabitLogarithmicLoss
