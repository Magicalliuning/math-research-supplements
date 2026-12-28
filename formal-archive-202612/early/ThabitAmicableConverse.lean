import ThabitProductPrimeFactors

/-! For the precise pair in Thābit's rule, each divisor sum is minimal exactly
when the corresponding odd entries are prime. This gives a converse for all `n ≥ 2`. -/
namespace ThabitAmicableConverse
open ArithmeticFunction
open ThabitRoughComposite (tripleAt)
open ThabitIntervalSieve (Triple)

abbrev left (n : ℕ) := 2^n*tripleAt n 0*tripleAt n 1
abbrev right (n : ℕ) := 2^n*tripleAt n 2

private theorem sigma_min {x : ℕ} (hx : 1<x) : x+1 ≤ sigma 1 x ∧ (sigma 1 x=x+1 ↔ x.Prime) := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,
      ←Nat.sum_properDivisors_eq_one_iff_prime]
  have one : 1≤∑ d ∈ x.properDivisors,d := Finset.single_le_sum (f:=id)
    (fun d _ => Nat.zero_le d) (Nat.one_mem_properDivisors_iff_one_lt.mpr hx)
  omega

private theorem minimal_product {a b c d : ℕ} (ha : 0<a) (hb : 0<b) (ac : a≤c) (bd : b≤d) :
    c*d=a*b ↔ c=a ∧ d=b := by
  constructor
  · intro eq
    constructor
    · by_contra! ne
      have lt := Nat.mul_lt_mul_of_pos_right (show a<c by omega) hb
      have le := Nat.mul_le_mul_left c bd
      omega
    · by_contra! ne
      have lt := Nat.mul_lt_mul_of_pos_left (show b<d by omega) ha
      have le := Nat.mul_le_mul_right d ac
      omega
  · rintro ⟨rfl,rfl⟩; rfl

private theorem props {a e : ℕ} (ha : 3≤a) (he : 1≤e) : 1<a*2^e-1 ∧ Odd (a*2^e-1) := by
  have size := Nat.mul_le_mul_left a (Nat.two_pow_pos e)
  have dv : 2∣a*2^e := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 he) a
  exact ⟨by omega,Nat.odd_iff.mpr (by omega)⟩

/-- Each equality tests exactly the odd factors on its own side of the pair. -/
theorem directional {n : ℕ} (hn : 2≤n) :
    ((sigma 1 (left n)=left n+right n) ↔ (tripleAt n 0).Prime ∧ (tripleAt n 1).Prime) ∧
    ((sigma 1 (right n)=left n+right n) ↔ (tripleAt n 2).Prime) ∧ left n<right n := by
  let M := 2^n
  let p := tripleAt n 0
  let q := tripleAt n 1
  let r := tripleAt n 2
  let S := sigma 1 M
  have vp : 1<p ∧ Odd p := props (by decide : 3≤3) (by omega : 1≤n-1)
  have vq : 1<q ∧ Odd q := props (by decide : 3≤3) (by omega : 1≤n)
  have vr : 1<r ∧ Odd r := props (by decide : 3≤9) (by omega : 1≤2*n-1)
  have shapes : q=2*p+1 ∧ r=2*p*(p+2)+1 := by
    by_cases h : 7<n
    · exact ThabitJointCertificate.thabit_values n h
    · have limit : n≤7 := by omega
      dsimp only [p,q,r]
      interval_cases n <;> decide
  have pq : p.Coprime q := by rw [shapes.1]; simp [Nat.coprime_add_iff_right]
  have pm : 3*M=2*(p+1) := by
    change 3*2^n=2*(3*2^(n-1)-1+1)
    have t := Nat.two_pow_pos (n-1)
    conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    omega
  have sm : S+1=2*M := by
    dsimp [S,M]; rw [sigma_one_apply_prime_pow Nat.prime_two,Nat.geomSum_eq le_rfl,pow_succ]
    have := Nat.two_pow_pos n; omega
  have mpos : 0<M := Nat.two_pow_pos _
  have spos : 0<S := by omega
  have rplus : r+1=(p+1)*(q+1) := by rw [shapes.1,shapes.2]; ring
  have total : S*(r+1)=M*p*q+M*r := by
    have scaled := congrArg (fun u : ℕ => u*(p+1)) pm
    have ident : 2*M*(r+1)=M*p*q+M*r+3*M*(p+1) := by rw [shapes.1,shapes.2]; ring
    have rest : 3*M*(p+1)=r+1 := by rw [scaled,shapes.2]; ring
    rw [rest,←sm,add_mul,one_mul] at ident
    omega
  have a : sigma 1 (M*p*q)=S*(sigma 1 p*sigma 1 q) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((vq.2.coprime_two_left.pow_left n).mul_left pq),
      isMultiplicative_sigma.map_mul_of_coprime (vp.2.coprime_two_left.pow_left n)]
    exact Nat.mul_assoc ..
  have b : sigma 1 (M*r)=S*sigma 1 r :=
    isMultiplicative_sigma.map_mul_of_coprime (vr.2.coprime_two_left.pow_left n)
  change ((sigma 1 (M*p*q)=M*p*q+M*r) ↔ p.Prime ∧ q.Prime) ∧
    ((sigma 1 (M*r)=M*p*q+M*r) ↔ r.Prime) ∧ M*p*q<M*r
  rw [←total,a,b]
  refine ⟨?_,?_,?_⟩
  · rw [rplus,Nat.mul_right_inj spos.ne', minimal_product (by omega) (by omega)
        (sigma_min vp.1).1 (sigma_min vq.1).1,(sigma_min vp.1).2,(sigma_min vq.1).2]
  · rw [Nat.mul_right_inj spos.ne',(sigma_min vr.1).2]
  · rw [Nat.mul_assoc]; apply Nat.mul_lt_mul_of_pos_left _ mpos
    rw [shapes.1,shapes.2]; nlinarith

theorem amicable_iff {n : ℕ} (hn : 2≤n) : IsAmicable (left n) (right n) ↔ Triple n := by
  obtain ⟨a,b,lt⟩ := directional hn
  rw [isAmicable_iff]
  change _ ↔ (tripleAt n 0).Prime ∧ (tripleAt n 1).Prime ∧ (tripleAt n 2).Prime
  have ne := lt.ne
  tauto

#print axioms directional
#print axioms amicable_iff
end ThabitAmicableConverse
