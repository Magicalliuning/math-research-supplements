import ThabitThirdSeedPeriods

/-! A quantitative order lower bound for the third term, including composite moduli. -/
namespace ThabitThirdPeriodGrowth
open ThabitPrimeSieve (third)
open ThabitThirdSeedPeriods (period)

private theorem coefficient {s P : ℕ} (hs : 0 < s) (hp : 0 < P)
    (ret : 2^P ≡ 1 [MOD 9*2^s-1]) : 9*2^s ≤ 9^(P/s) := by
  let M := 9*2^s-1
  let j := P/s
  let r := P%s
  have split : s*j+r=P := Nat.div_add_mod ..
  have rem : r < s := Nat.mod_lt _ hs
  have e := Nat.two_pow_pos s
  have small : 2^r < M := by dsimp [M]; have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) rem.le; omega
  have base : 9*2^s≡1 [MOD M] := Nat.modEq_sub (Nat.mul_pos (by decide) e)
  have eq : 2^r≡9^j [MOD M] := calc
    _ ≡ (9*2^s)^j*2^r [MOD M] := by simpa using (base.pow j).symm.mul_right (2^r)
    _ = 9^j*2^P := by rw [←split,pow_add,pow_mul,mul_pow]; ring
    _ ≡ _ [MOD M] := by simpa using ret.mul_left (9^j)
  by_contra! lt
  change (9:ℕ)^j < 9*2^s at lt
  have same : 2^r=9^j := by
    by_cases edge : 9^j=M
    · change 2^r%M=9^j%M at eq
      rw [edge,Nat.mod_self,Nat.mod_eq_of_lt small] at eq
      exact False.elim ((Nat.two_pow_pos r).ne' eq)
    · exact eq.eq_of_lt_of_lt small (by change (9:ℕ)^j ≠ 9*2^s-1 at edge; change (9:ℕ)^j < 9*2^s-1; omega)
  have r0 : r=0 := by
    obtain ⟨h,odd⟩ := (show Odd ((9:ℕ)^j) from (by decide : Odd (9:ℕ)).pow)
    cases hr : r with
    | zero => rfl
    | succ k => rw [hr,pow_succ] at same; omega
  have j0 : j=0 := by
    rw [r0,pow_zero] at same
    cases hj : j with
    | zero => rfl
    | succ k => rw [hj,pow_succ] at same; omega
  simp [r0,j0] at split; omega

theorem period_two {m P : ℕ} (hm : 73 ≤ m) (hp : 0 < P) (ret : 2^P≡1 [MOD third m]) :
    5*m*(m+1) ≤ 4*P := by
  let s := 2*m-1
  have hs : 0 < s := by dsimp [s]; omega
  have mag := coefficient (s:=s) hs hp ret
  let j := P/s
  change 9*2^s ≤ 9^j at mag
  have j0 : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,pow_zero] at mag
    have := Nat.two_pow_pos s; omega
  have mag' : 2^s ≤ 9^(j-1) := by
    rw [show j=(j-1)+1 by omega,pow_succ] at mag; omega
  have comp : 2^(s*11) ≤ 2^(35*(j-1)) := calc
    _ = (2^s)^11 := pow_mul ..
    _ ≤ (9^(j-1))^11 := Nat.pow_le_pow_left mag' _
    _ = (9^11)^(j-1) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (2^35)^(j-1) := Nat.pow_le_pow_left (by decide : (9:ℕ)^11 ≤ 2^35) _
    _ = _ := (pow_mul ..).symm
  have exponent := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp comp
  have times := Nat.mul_le_mul_left s (show 11*s+35 ≤ 35*j by omega)
  have part : s*j ≤ P := Nat.mul_div_le P s
  have two : s+1=2*m := by dsimp [s]; omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
  rw [ha] at two ⊢
  have sx : s=145+2*a := by omega
  rw [sx] at times part
  nlinarith only [times,part,Nat.zero_le a,Nat.zero_le (a*a)]

theorem period_four {m : ℕ} (hm : 73 ≤ m) : 5*m*(m+1) ≤ 8*period m := by
  have h := ThabitThirdSeedPeriods.positive (m:=m) (by omega)
  have ret : 2^(2*period m) ≡ 1 [MOD third m] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul,show (2:ZMod (third m))^2=4 by norm_num,period] using pow_orderOf_eq_one (4 : ZMod (third m))
  have := period_two hm (show 0 < 2*period m by omega) ret; omega

#print axioms period_two
#print axioms period_four
end ThabitThirdPeriodGrowth
