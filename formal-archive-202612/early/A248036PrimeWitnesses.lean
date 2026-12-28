import OMAReductions.R_oeis_a248036_R1
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Prime witnesses for OEIS A248036, using the positive divisor sum
as in the upstream formal statement and Zhi-Wei Sun's published examples. -/

namespace A248036PrimeWitnesses

private abbrev σ := ArithmeticFunction.sigma 1

def Witness (n m : ℕ) : Prop := 0 < m ∧ m+n ∣ σ m^2+σ n^2

/-- This also treats the convention σ(0)=0, with the signed square
(0−1)^2=1. On positive inputs the first summand is (n−1)^2. -/
def fixedSum : ℕ → ℕ
  | 0 => 1
  | k+1 => k^2+σ (k+1)^2

private theorem sigma_prime {q : ℕ} (hq : q.Prime) : σ q = q+1 := by
  simpa [Finset.sum_range_succ,add_comm] using
    (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hq)

private theorem sigma_square {p : ℕ} (hp : p.Prime) : σ (p^2) = 1+p+p^2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private theorem shift (q n s : ℤ) :
    (q+n ∣ (q+1)^2+s^2) ↔ (q+n ∣ (n-1)^2+s^2) := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k-(q-n+2),?_⟩
    linear_combination hk
  · rintro ⟨k,hk⟩
    refine ⟨k+(q-n+2),?_⟩
    linear_combination hk

theorem prime_iff {n q : ℕ} (hq : q.Prime) :
    Witness n q ↔ q+n ∣ fixedSum n := by
  rw [Witness,and_iff_right hq.pos,sigma_prime hq]
  cases n with
  | zero =>
    simp only [Nat.add_zero,ArithmeticFunction.map_zero,zero_pow (by decide : 2 ≠ 0),
      fixedSum]
    have h := shift (q:ℤ) 0 0
    norm_num at h
    exact_mod_cast h
  | succ k =>
    have h := shift (q:ℤ) (k+1) (σ (k+1))
    simp only [add_sub_cancel_right] at h
    exact_mod_cast h

private theorem fixedSum_pos (n : ℕ) : 0 < fixedSum n := by
  cases n with
  | zero => decide
  | succ k =>
    have := ArithmeticFunction.sigma_pos 1 (k+1) (by omega)
    dsimp [fixedSum]
    positivity

/-- Iterate divisors of a fixed positive integer, then retain prime offsets. -/
def candidates (n : ℕ) : Finset ℕ :=
  (((fixedSum n).divisors).image fun d => d-n).filter Nat.Prime

theorem mem_candidates {n q : ℕ} : q ∈ candidates n ↔ q.Prime ∧ Witness n q := by
  simp only [candidates,Finset.mem_filter,Finset.mem_image,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨d,⟨hd,_⟩,hsub⟩,hq⟩
    have hpos := hq.pos
    have eq : d=q+n := by omega
    exact ⟨hq,(prime_iff hq).mpr (eq ▸ hd)⟩
  · rintro ⟨hq,h⟩
    exact ⟨⟨q+n,⟨(prime_iff hq).mp h,(fixedSum_pos n).ne'⟩,by omega⟩,hq⟩

theorem empty_at_zero_one : candidates 0 = ∅ ∧ candidates 1 = ∅ := by decide +kernel

private theorem two_excluded {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    ¬Witness (p^2) 2 := by
  intro h
  have hk := h.2
  rw [sigma_prime (by decide : Nat.Prime 2),sigma_square hp] at hk
  have hp2 := hp.two_le
  have c : 1+p+p^2 ≡ p-1 [MOD 2+p^2] := by
    change (1+p+p^2) % (2+p^2) = (p-1) % (2+p^2)
    rw [show 1+p+p^2=(p-1)+(2+p^2) by omega]
    simp
  have hred : 2+p^2 ∣ 9+(p-1)^2 := Nat.modEq_zero_iff_dvd.mp
    (((Nat.ModEq.refl 9).add (c.pow 2)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hk))
  by_cases h3 : p=3
  · subst p
    norm_num at hred
  · have odd := hp.eq_two_or_odd.resolve_left hne
    have hp5 : 5 ≤ p := by omega
    have small : 9+(p-1)^2 < 2+p^2 := by
      have e : p-1+1=p := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) e]
    have := Nat.le_of_dvd (by positivity : 0<9+(p-1)^2) hred
    omega

theorem no_prime_on_prime_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬Witness (p^2) q := by
  intro h
  by_cases hp2 : p=2
  · subst p
    have ht : candidates (2^2) = ∅ := by decide +kernel
    have hm := mem_candidates.mpr ⟨hq,h⟩
    rw [ht] at hm
    exact Finset.notMem_empty _ hm
  by_cases hq2 : q=2
  · subst q
    exact two_excluded hp hp2 h
  have pc : p ≡ 1 [MOD 2] := hp.eq_two_or_odd.resolve_left hp2
  have qc : q ≡ 1 [MOD 2] := hq.eq_two_or_odd.resolve_left hq2
  have den : 2 ∣ q+p^2 := Nat.modEq_zero_iff_dvd.mp
    ((qc.add (pc.pow 2)).trans (by decide))
  have hs := h.2
  rw [sigma_prime hq,sigma_square hp] at hs
  have one : 1 ≡ 1 [MOD 2] := Nat.ModEq.refl 1
  have odds := ((qc.add one).pow 2).add (((one.add pc).add (pc.pow 2)).pow 2)
  have bad := odds.symm.trans (Nat.modEq_zero_iff_dvd.mpr (den.trans hs))
  exact (by decide : ¬ (1+1)^2+(1+1+1^2)^2 ≡ 0 [MOD 2]) bad

/-- For distinct primes p,q this gives a root test modulo the proposed
prime witness q, at the input n=q*p². -/
theorem scaled_prime_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) :
    Witness (q*p^2) q ↔ q ∣ p^2+2*p+2 := by
  have hc : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hqp
  have sig : σ (q*p^2) = (q+1)*(1+p+p^2) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2),
      sigma_prime hq,sigma_square hp]
  rw [Witness,and_iff_right hq.pos,sigma_prime hq,sig]
  rw [show q+q*p^2=(p^2+1)*q by ring,
    show (q+1)^2+((q+1)*(1+p+p^2))^2=(p^2+1)*((q+1)^2*(p^2+2*p+2)) by ring,
    Nat.mul_dvd_mul_iff_left (by positivity)]
  have c : q+1 ≡ 1 [MOD q] := by simp [Nat.ModEq]
  have k : (q+1)^2*(p^2+2*p+2) ≡ p^2+2*p+2 [MOD q] := by
    simpa using (c.pow 2).mul (Nat.ModEq.refl (p^2+2*p+2))
  exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp (k.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)),
    fun h => Nat.modEq_zero_iff_dvd.mp (k.trans (Nat.modEq_zero_iff_dvd.mpr h))⟩

private theorem residue_five (p : ℕ) :
    5 ∣ p^2+2*p+2 ↔ p%5=1 ∨ p%5=2 := by
  have c : p ≡ p%5 [MOD 5] := by simp [Nat.ModEq]
  have two : 2 ≡ 2 [MOD 5] := Nat.ModEq.refl 2
  have k := ((c.pow 2).add (two.mul c)).add two
  rw [←Nat.modEq_zero_iff_dvd]
  have eqv : (p^2+2*p+2 ≡ 0 [MOD 5]) ↔ ((p%5)^2+2*(p%5)+2 ≡ 0 [MOD 5]) :=
    ⟨fun h=>k.symm.trans h,fun h=>k.trans h⟩
  rw [eqv]
  have lt := Nat.mod_lt p (by decide : 0<5)
  generalize p%5 = r at *
  interval_cases r <;> decide

theorem five_iff {p : ℕ} (hp : p.Prime) :
    Witness (5*p^2) 5 ↔ p%5=1 ∨ p%5=2 := by
  by_cases h5 : p=5
  · subst p
    unfold Witness
    decide +kernel
  rw [scaled_prime_iff hp (by decide : Nat.Prime 5) (Ne.symm h5),residue_five]

theorem both_unbounded (B : ℕ) :
    (∃ n > B, ∀ q : ℕ, q.Prime → ¬Witness n q) ∧
    (∃ n > B, Witness n 5) := by
  obtain ⟨p,hp,hB,hm⟩ := Nat.exists_prime_gt_modEq_one B (by decide : 5 ≠ 0)
  have hl : p ≤ p^2 := by nlinarith [Nat.mul_le_mul_left p hp.one_lt.le]
  have h5 : Witness (5*p^2) 5 := (five_iff hp).mpr (Or.inl hm)
  exact ⟨⟨p^2,by omega,fun _ hq => no_prime_on_prime_square hp hq⟩,⟨5*p^2,by omega,h5⟩⟩

end A248036PrimeWitnesses

#print axioms A248036PrimeWitnesses.prime_iff
#print axioms A248036PrimeWitnesses.mem_candidates
#print axioms A248036PrimeWitnesses.empty_at_zero_one
#print axioms A248036PrimeWitnesses.no_prime_on_prime_square
#print axioms A248036PrimeWitnesses.scaled_prime_iff
#print axioms A248036PrimeWitnesses.five_iff
#print axioms A248036PrimeWitnesses.both_unbounded
