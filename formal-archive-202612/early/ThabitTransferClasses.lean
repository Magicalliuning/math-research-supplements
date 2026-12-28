import ThabitThirdResidueClass

/-! Transfer a known divisor between the linear and quadratic entries. The
formulas also apply to composite divisors of finite multiplicative order. -/
namespace ThabitTransferClasses
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)

private theorem centered {d a e : ℕ} (ha : 0<a) : d ∣ a*2^e-1 ↔ (a:ZMod d)*2^e=1 := by
  have pos : 0 < a*2^e := Nat.mul_pos ha (Nat.two_pow_pos _)
  rw [←Nat.modEq_iff_dvd' pos,Nat.ModEq.comm,←ZMod.natCast_eq_natCast_iff]; push_cast; rfl

private theorem unique_power {d : ℕ} {c z : ZMod d} {m e : ℕ} (seed : c*z^m=1) :
    c*z^e=1 ↔ z^e=z^m := by
  constructor
  · intro h
    calc z^e=(c*z^m)*z^e := by rw [seed,one_mul]
         _=(c*z^e)*z^m := by ring
         _=z^m := by rw [h,one_mul]
  · intro h; rwa [h]

private theorem square {d : ℕ} (e : ℕ) : ((3:ZMod d)*2^e)^2=9*2^(2*e) := by
  rw [mul_pow,←pow_mul,Nat.mul_comm e 2]; norm_num

/-- From a linear seed, the congruence alone characterizes every quadratic hit. -/
theorem third_from_linear {d e n t : ℕ} (seed : d ∣ thabitNumber e)
    (ord : orderOf (2:ZMod d)=t) (pos : 0<t) : d ∣ third n ↔ 2*n-1 ≡ 2*e [MOD t] := by
  have linear := (centered (d:=d) (e:=e) (by decide : 0<3)).mp seed
  simp only [Nat.cast_ofNat] at linear
  have sq : (9:ZMod d)*2^(2*e)=1 := by rw [←square,linear,one_pow]
  have f : IsOfFinOrder (2:ZMod d) := isOfFinOrder_iff_pow_eq_one.mpr ⟨t,pos,ord ▸ pow_orderOf_eq_one _⟩
  unfold third; rw [centered (by decide),Nat.cast_ofNat,unique_power sq,f.pow_eq_pow_iff_modEq,ord]

/-- A quadratic seed determines the exponent after squaring. The test on 3
chooses the correct square root and works even over a non-field. -/
theorem linear_from_third {d m e t : ℕ} (hm : 0 < m) (seed : d ∣ third m)
    (ord : orderOf (2:ZMod d)=t) (pos : 0<t) : d ∣ thabitNumber e ↔
      (3:ZMod d)^t=1 ∧ 2*e ≡ 2*m-1 [MOD t] := by
  have start := (centered (d:=d) (e:=2*m-1) (by decide : 0<9)).mp seed
  simp only [Nat.cast_ofNat] at start
  have z : (2:ZMod d)^t=1 := ord ▸ pow_orderOf_eq_one _
  have f : IsOfFinOrder (2:ZMod d) := isOfFinOrder_iff_pow_eq_one.mpr ⟨t,pos,z⟩
  have eq : ((3:ZMod d)*2^e)^2=1 ↔ 2*e ≡ 2*m-1 [MOD t] := by
    rw [square,unique_power start,f.pow_eq_pow_iff_modEq,ord]
  unfold thabitNumber; rw [centered (by decide),Nat.cast_ofNat]
  have powers : ((3:ZMod d)*2^e)^t=3^t := by rw [mul_pow,pow_right_comm (2:ZMod d) e t,z,one_pow,mul_one]
  constructor
  · intro h; exact ⟨by rw [←powers,h,one_pow],eq.mp (by rw [h,one_pow])⟩
  · rintro ⟨root,cong⟩
    have odd : Odd t := by
      rw [Nat.odd_iff]; by_contra! bad
      have div : 2 ∣ t := by omega
      have impossible := cong.of_dvd div
      change (2*e)%2=(2*m-1)%2 at impossible; omega
    obtain ⟨j,hj⟩ := odd
    have done : ((3:ZMod d)*2^e)^t=1 := powers.trans root
    rw [hj,pow_succ,pow_mul,eq.mpr cong,one_pow,one_mul] at done
    exact done

#print axioms third_from_linear
#print axioms linear_from_third
end ThabitTransferClasses
