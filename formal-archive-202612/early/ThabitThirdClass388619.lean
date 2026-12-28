import ThabitTransferClasses

/-! The divisor found in the extended sweep at exponent 388619 occurs in an
exact progression of third terms. It divides neither linear entry at any index. -/
namespace ThabitThirdClass388619
open ThabitIntervalSieve (Triple)
open ThabitPrimeSieve (third)
open ThabitNumber (thabitNumber)

private abbrev D := 6938546513
private abbrev T := 1734636628

private theorem period : orderOf (4:ZMod D)=T :=
  ThabitThirdResidueClass.order_of_test (by decide +kernel)

private theorem seed : D∣third 388619 :=
  (ThabitThirdWideFactor.proper (bits:=20) (width:=33) (by decide +kernel)).2.2

theorem exact_class {n : ℕ} (hn : 0<n) : D∣third n ↔ n≡388619 [MOD T] :=
  ThabitThirdResidueClass.exact_class (by decide) hn seed period (by decide)

theorem no_linear (e : ℕ) : ¬D∣thabitNumber e := by
  intro lin
  let u := orderOf (2:ZMod D)
  have ret : (2:ZMod D)^(2*T)=1 := by rw [pow_mul,show (2:ZMod D)^2=4 by norm_num,←period]; exact pow_orderOf_eq_one _
  have pos : 0<u := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2*T,by decide,ret⟩).orderOf_pos
  have du : T∣u := by rw [←period,show (4:ZMod D)=(2:ZMod D)^2 by norm_num]; exact orderOf_pow_dvd 2
  have c := (ThabitTransferClasses.third_from_linear (n:=388619) lin (t:=u) rfl pos).mp seed
  have odd := c.of_dvd ((by decide : 2∣T).trans du)
  change (2*388619-1)%2=(2*e)%2 at odd
  omega

theorem excluded {n : ℕ} (hn : 0<n) (congr : n≡388619 [MOD T]) : ¬Triple n := by
  have hit := (exact_class hn).mpr congr
  have rem : n%T=388619 := by change n%T=388619%T at congr; exact congr
  have large := Nat.mod_le n T
  have sz := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 33 ≤ 2*n-1 by omega)
  intro hp
  exact Nat.not_prime_of_dvd_of_lt hit (by decide) (by change 6938546513 < 9*2^(2*n-1)-1; norm_num at sz; omega) hp.2.2

#print axioms exact_class
#print axioms no_linear
#print axioms excluded
end ThabitThirdClass388619
