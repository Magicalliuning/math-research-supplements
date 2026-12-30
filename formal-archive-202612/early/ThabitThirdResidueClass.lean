import ThabitThirdWideFactor
import Mathlib.GroupTheory.OrderOfElement

/-! Once one divisor is known, its full set of positive exponent positions is
one congruence class for the order of four. The modulus need not be prime. -/
namespace ThabitThirdResidueClass
open ThabitPrimeSieve (third)
open ThabitArchivedSieve (pow2Mod)

private theorem reduction {d n : ℕ} (hn : 0 < n) : d ∣ third n ↔ (18:ZMod d)*4^(n-1)=1 := by
  have h : 9*2^(2*n-1)=18*4^(n-1) := by
    rw [show 2*n-1=2*(n-1)+1 by omega,pow_succ,pow_mul]; ring
  unfold third; rw [h]
  have pos : 0<18*4^(n-1) := by positivity
  rw [←Nat.modEq_iff_dvd' pos,Nat.ModEq.comm,←ZMod.natCast_eq_natCast_iff]
  push_cast; rfl

/-- The same equivalence works for composite divisors because a first solution
makes the required coefficient cancellable. -/
theorem exact_class {d m n t : ℕ} (hm : 0 < m) (hn : 0 < n) (hit : d ∣ third m)
    (ord : orderOf (4:ZMod d)=t) (pos : 0<t) : d ∣ third n ↔ n ≡ m [MOD t] := by
  have seed := (reduction hm).mp hit
  have finite : IsOfFinOrder (4:ZMod d) := isOfFinOrder_iff_pow_eq_one.mpr ⟨t,pos,ord ▸ pow_orderOf_eq_one _⟩
  have cancel : (18:ZMod d)*4^(n-1)=1 ↔ (4:ZMod d)^(n-1)=4^(m-1) := by
    constructor
    · intro h
      calc (4:ZMod d)^(n-1)=(18*4^(m-1))*4^(n-1) := by rw [seed,one_mul]
           _ = (18*4^(n-1))*4^(m-1) := by ring
           _ = 4^(m-1) := by rw [h,one_mul]
    · intro h; rwa [h]
  rw [reduction hn,cancel,finite.pow_eq_pow_iff_modEq,ord]
  have nm : n-1+1=n := by omega
  have mm : m-1+1=m := by omega
  constructor
  · intro eq; simpa only [nm,mm] using eq.add_right 1
  · intro eq; apply Nat.ModEq.add_right_cancel' 1; rwa [nm,mm]

private theorem small_power {d t e : ℕ} (hd : 1<d) (he : e≤t) (sz : 2*t<2^34) :
    pow2Mod d 34 (2*e)=1 ↔ (4:ZMod d)^e=1 := by
  have pow := ThabitThirdFactor.pow2Mod_spec d 34 (2*e) (by omega)
  have z : pow2Mod d 34 (2*e)%d=pow2Mod d 34 (2*e) := by
    change (_ % d) % d = _ % d
    exact Nat.mod_mod ..
  change pow2Mod d 34 (2*e)%d=2^(2*e)%d at pow
  have r : (4:ℕ)^e = 2^(2*e) := by rw [pow_mul]; rfl
  have convert : (4:ℕ)^e ≡ 1 [MOD d] ↔ (4:ZMod d)^e=1 := by
    rw [←ZMod.natCast_eq_natCast_iff]; push_cast; rfl
  rw [←convert]; change _ ↔ 4^e%d=1%d
  rw [r,←pow,z,Nat.mod_eq_of_lt hd]

def orderTest (d t : ℕ) : Bool :=
  decide (1<d ∧ 0<t ∧ 2*t<2^34) && (pow2Mod d 34 (2*t)==1) &&
    t.primeFactorsList.all (fun p => pow2Mod d 34 (2*(t/p))!=1)

theorem order_of_test {d t : ℕ} (test : orderTest d t=true) : orderOf (4:ZMod d)=t := by
  simp only [orderTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  obtain ⟨⟨⟨hd,ht,sz⟩,power⟩,checks⟩ := test
  apply orderOf_eq_of_pow_and_pow_div_prime ht
  · exact (small_power hd le_rfl sz).mp power
  · intro p hp dv one
    have fail := List.all_eq_true.mp checks p ((Nat.mem_primeFactorsList ht.ne').mpr ⟨hp,dv⟩)
    have passed := (small_power hd (Nat.div_le_self t p) sz).mpr one
    simp [passed] at fail

#print axioms exact_class
#print axioms order_of_test
end ThabitThirdResidueClass
