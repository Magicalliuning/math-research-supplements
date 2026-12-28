import ThabitAdditional351328
import ThabitTransferClasses
import Mathlib.Tactic.ReduceModChar

/-! Exact positions of a 35-bit factor in the three sequences, and the
updated finite list of possible common prime exponents through 393216. -/
namespace ThabitFactor385480
open ThabitIntervalSieve (Triple)
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)
private abbrev P := 21370498439
private abbrev T := 10685249219
private abbrev L := 5343010089

private theorem order : orderOf (2:ZMod P)=T := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · change (2:ZMod 21370498439)^10685249219=1; reduce_mod_char
  · intro q pr dv
    have mem := (Nat.mem_primeFactorsList (by decide : T≠0)).mpr ⟨pr,dv⟩
    have fac : T.primeFactorsList=[23,464576053] := by decide +kernel
    rw [fac] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> change (2:ZMod 21370498439)^(10685249219/_)≠1 <;> reduce_mod_char <;> decide

private theorem seed : P ∣ third 385480 :=
  (ThabitThirdWideFactor.proper (bits:=20) (width:=35) (by decide +kernel)).2.2

theorem linear {e : ℕ} : P ∣ thabitNumber e ↔ e ≡ L [MOD T] := by
  rw [ThabitTransferClasses.linear_from_third (by decide) seed order (by decide)]
  have three : (3:ZMod P)^T=1 := by change (3:ZMod 21370498439)^10685249219=1; reduce_mod_char
  have twice : 2*L ≡ 2*385480-1 [MOD T] := by decide
  constructor
  · intro h; exact Nat.ModEq.cancel_left_of_coprime (by decide : T.gcd 2=1) (h.2.trans twice.symm)
  · intro h; exact ⟨three,(h.mul_left 2).trans twice⟩

theorem quadratic {n : ℕ} (hn : 0<n) : P ∣ third n ↔ n ≡ 385480 [MOD T] := by
  apply ThabitThirdResidueClass.exact_class (by decide) hn seed _ (by decide)
  rw [show (4:ZMod P)=(2:ZMod P)^2 by norm_num,orderOf_pow' _ (by decide : (2:ℕ)≠0),order]
  decide

theorem excluded : ¬Triple 385480 := ThabitArchivedSieve.sound (d:=P) (by decide +kernel)

def remaining := ThabitAdditional351328.remaining.erase 385480

theorem candidates {n : ℕ} (hn : 7<n) (hi : n≤393216) (hp : Triple n) : n∈remaining :=
  (List.mem_erase_of_ne (show n≠385480 by rintro rfl; exact excluded hp)).mpr (ThabitAdditional351328.candidates hn hi hp)

theorem count : remaining.length=113 ∧ remaining.Nodup := by decide +kernel

#print axioms linear
#print axioms quadratic
#print axioms candidates
#print axioms count
end ThabitFactor385480
