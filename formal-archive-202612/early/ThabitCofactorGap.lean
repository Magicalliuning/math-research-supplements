import ThabitRoughSigmaGap

/-! Extracting bounded prime powers successively from a composite with nearly maximal valuation. -/
namespace ThabitCofactorGap
open ArithmeticFunction
open ThabitDyadicSigma (sigmaPart part)
open ThabitDyadicProducts (Allowed)

/-- Once `s>1` has been extracted, a common divisor of small cofactor still
forces a small prime in the remaining coprime factor `t`. -/
theorem tail_factor {s t c d : ℕ} (hs : 1 < s) (ht : 1 < t) (cop : s.Coprime t)
    (shape : s*t+1=c*d) (hit : d∣sigma 1 (s*t)) :
    ∃ p, p.Prime ∧ p∣t ∧ p ≤ (c*sigma 1 s+1)*t.primeFactors.card := by
  by_contra! no
  let w := t.primeFactors.card
  let A := sigma 1 s
  let B := (c*A+1)*w
  have count : w ≤ B := by dsimp [B]; rw [Nat.add_mul,one_mul]; omega
  have rough (p : ℕ) (pp : p.Prime) (dv : p∣t) : B < p := no p pp dv
  have bound := ThabitRoughSigmaGap.abundance (by omega : 0 < t) rough count
  have dif : B+1-w=c*A*w+1 := by dsimp [B]; rw [Nat.add_mul,one_mul]; omega
  change (B+1-w)*sigma 1 t ≤ (B+1)*t at bound
  rw [dif] at bound
  have aPos : 0 < A := sigma_pos_iff.mpr (by omega)
  have excess : t+1 ≤ sigma 1 t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have b : 1 ≤ ∑ z ∈ t.properDivisors,z := Finset.single_le_sum (f:=id) (fun b _ => Nat.zero_le b) (Nat.one_mem_properDivisors_iff_one_lt.mpr ht); omega
  have delta : c*d*A < s*(A*sigma 1 t) := by
    rw [←shape]
    have low := Nat.mul_le_mul_left s excess
    have lt : s*t+1 < s*sigma 1 t := by nlinarith only [low,hs]
    simpa only [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_lt_mul_of_pos_right lt aPos
  rw [isMultiplicative_sigma.map_mul_of_coprime cop] at hit
  obtain ⟨j,hj⟩ := hit
  change A*sigma 1 t=d*j at hj
  rw [hj] at delta
  have jump : c*A<s*j := Nat.lt_of_mul_lt_mul_left (a:=d) (by simpa only [mul_comm,mul_assoc,mul_left_comm] using delta)
  have step := Nat.mul_le_mul_left d (show c*A+1 ≤ s*j by omega)
  have step' : d*(c*A+1) ≤ s*(A*sigma 1 t) := by simpa only [hj,mul_assoc,mul_comm,mul_left_comm] using step
  have l := Nat.mul_le_mul_left (c*A*w+1) step'
  have r := Nat.mul_le_mul_left (s*A) bound
  have all := l.trans (show (c*A*w+1)*(s*(A*sigma 1 t)) ≤ s*A*((B+1)*t) by simpa only [mul_comm,mul_assoc,mul_left_comm] using r)
  dsimp [B] at all
  have eq := congrArg (fun i : ℕ => A*((c*A+1)*w+1)*i) shape
  have dp : 0 < d := by by_contra! h; simp [show d=0 by omega] at shape
  nlinarith only [all,eq,aPos,dp,Nat.zero_le (A*((c*A+1)*w)),Nat.zero_le (d*(c*A*w))]

private theorem triangular (k : ℕ) : k*(k+1) ≤ 2*2^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ 2
    · interval_cases k <;> decide
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      have prev := ih j (by omega)
      rw [pow_succ]; nlinarith only [prev,Nat.mul_le_mul_right (j+1) (show 2≤j by omega)]

/-- A bounded prime can contribute only a bounded power when the divisor sum
retains a prescribed fraction of the original size as its two-part. -/
theorem exponent_bound {x p k t c : ℕ} (pp : p.Prime) (odd : Odd p) (kp : 0 < k)
    (tp : 0 < t) (cop : (p^k).Coprime t) (fac : x=p^k*t) (st : sigmaPart t ≤ 2*t)
    (near : x < c*sigmaPart x) : k ≤ 4*c*(p+1) := by
  have pk : sigmaPart (p^k) ≤ (p+1)*(k+1) := by
    rcases Nat.even_or_odd k with even|oddK
    · rw [ThabitDyadicSigma.even_exponent pp odd even]; exact Nat.mul_pos (by omega) (by omega)
    · have eq := ThabitDyadicSigma.odd_exponent pp odd oddK
      have lim := Nat.mul_le_mul (ThabitDyadicSigma.part_le (by omega : 0 < p+1)) (ThabitDyadicSigma.part_le (by omega : 0 < k+1))
      omega
  rw [fac,ThabitDyadicSigma.sigmaPart_mul (pow_pos pp.pos _) tp cop] at near
  have lhs := near.trans_le (Nat.mul_le_mul_left c (Nat.mul_le_mul pk st))
  have lt : p^k < (2*c)*((p+1)*(k+1)) := Nat.lt_of_mul_lt_mul_right (show p^k*t < ((2*c)*((p+1)*(k+1)))*t by nlinarith only [lhs])
  have small := (Nat.pow_le_pow_left pp.two_le k).trans_lt lt
  have tri := (triangular k).trans (Nat.mul_le_mul_left 2 small.le)
  exact Nat.le_of_mul_le_mul_right (show k*(k+1) ≤ (4*c*(p+1))*(k+1) by nlinarith only [tri]) (by omega : 0 < k+1)

#print axioms tail_factor
#print axioms exponent_bound
end ThabitCofactorGap
