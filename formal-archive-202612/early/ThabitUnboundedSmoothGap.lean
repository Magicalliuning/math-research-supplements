import ThabitFrontierSmoothSieve

/-! For unrestricted exponents, a smooth composite escaping the finite sieve
must lose at least 85000005 powers of two and gain at least 53715833 powers of
three relative to its successor. -/
namespace ThabitUnboundedSmoothGap
open ArithmeticFunction Finset
open ThabitSmallSmoothFactors (small)
open ThabitSmoothDivisorSums (Smooth)

private theorem strict {x : ℕ} (big : 1<x) (comp : ¬x.Prime) : x+1<sigma 1 x := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have one : 1 ≤ ∑ b ∈ x.properDivisors,b := Finset.single_le_sum (f:=id) (fun b _ => Nat.zero_le b) (Nat.one_mem_properDivisors_iff_one_lt.mpr big)
  have ne := mt Nat.sum_properDivisors_eq_one_iff_prime.mp comp
  omega

private theorem loss_bound {V E a b : ℕ} (height : (2:ℕ)^E < 3^V) (large : V ≤ b)
    (near : 3^b < 2^(a+1)) : E ≤ a := by
  have high := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) large
  have exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp ((height.trans_le high).trans near)
  omega

theorem loss {c e u v : ℕ} (coef : c=3 ∨ c=9) (lo : 5 ≤ e)
    (avoid : ∀ p∈small, ¬p∣c*2^e-1) (comp : ¬(c*2^e-1).Prime)
    (smooth : sigma 1 (c*2^e-1)=2^u*3^v) :
    u+85000005 ≤ e ∧ (if c=3 then 1 else 2)+53715833 ≤ v := by
  let x := c*2^e-1
  let j := if c=3 then 1 else 2
  have h : sigma 1 x=2^u*3^v := smooth
  have sm : Smooth (sigma 1 x) := ⟨u,v,by rw [h]⟩
  have cj : c=3^j := by rcases coef with rfl|rfl <;> norm_num [j]
  have pos := Nat.two_pow_pos e
  have mag := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lo
  have plus : x+1=c*2^e := by dsimp [x]; rcases coef with rfl|rfl <;> omega
  have big : 1<x := by dsimp [x]; rcases coef with rfl|rfl <;> omega
  have above := strict big comp
  have ev := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)) c
  have odd : Odd x := Nat.odd_iff.mpr (by dsimp [x]; omega)
  have rough (p : ℕ) (pr : p.Prime) (dv : p∣x) : 2^33 < p := by
    by_contra! bound
    exact avoid p (ThabitSmallSmoothFactors.covers pr bound ((ThabitSmoothDivisorSums.factors odd sm).2 p pr dv)) dv
  have mass := ThabitSmoothRoughAbundance.abundance odd sm (B:=2^33) (by decide) 21 (by decide) (fun p pr dv => (rough p pr dv).le.trans (Nat.le_succ _))
  have closeQ : (8589934547:ℚ)*sigma 1 x ≤ 8589934592*x := by norm_num at mass; exact mass
  have close : 8589934547 * sigma 1 x ≤ 8589934592 * x := by exact_mod_cast closeQ
  have gap : 100000000*sigma 1 x < 100000001*(x+1) := by omega
  have u_lt : u<e := by
    by_contra! ge
    exact comp ((ThabitDyadicPrimality.prime_iff coef lo).mpr (show 2^e∣sigma 1 x from (Nat.pow_dvd_pow 2 ge).trans (h ▸ dvd_mul_right ..)))
  have jle : j ≤ v := by
    by_contra! less
    have wrong := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) u_lt.le) (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) less.le)
    rw [plus,cj,h] at above; rw [Nat.mul_comm (3^j) _] at above; omega
  let a := e-u; let b := v-j; let f := 2^u*3^j
  have fpos : 0<f := by dsimp [f]; positivity
  have xp : x+1=f*2^a := by rw [plus,cj,show e=u+a by dsimp [a]; omega,pow_add]; dsimp [f]; ring
  have sp : sigma 1 x=f*3^b := by rw [h,show v=j+b by dsimp [b]; omega,pow_add]; dsimp [f]; ring
  rw [xp,sp] at above gap
  have large : 53715833 ≤ b := by
    by_contra! short
    have bad := Nat.mul_le_mul_left f (ThabitFrontierPowerGap.frontier short (Nat.lt_of_mul_lt_mul_left above))
    nlinarith only [bad,gap]
  have near : 3^b < 2^(a+1) := by
    rw [pow_succ]
    apply Nat.lt_of_mul_lt_mul_left (a:=f)
    nlinarith only [gap,Nat.mul_pos fpos (Nat.two_pow_pos a)]
  have lower := loss_bound ThabitFrontierPowerGap.height large near
  change u+85000005 ≤ e ∧ j+53715833 ≤ v
  dsimp [a,b] at lower large
  omega

#print axioms loss
end ThabitUnboundedSmoothGap
