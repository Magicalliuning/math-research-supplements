import ThabitSmoothDescent
import ThabitThirdResidueClass
import ThabitPeriodTail

/-! For whole third terms, control the number of seed indices and the tail of the
reciprocal periods. -/
namespace ThabitThirdSeedPeriods
open ThabitPrimeSieve (third)
open Finset

noncomputable def period (m : ℕ) := orderOf (4 : ZMod (third m))

theorem positive {m : ℕ} (hm : 0 < m) : 0 < period m := by
  let d := third m
  have ep := Nat.two_pow_pos (2*m-1)
  have pos : 0 < d := by dsimp [d,third]; omega
  have e2 := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ 2*m-1 by omega)) 9
  have odd : Odd d := Nat.odd_iff.mpr (by dsimp [d,third]; omega)
  have cop : Nat.Coprime 4 d := odd.coprime_two_left.pow_left 2
  have h := Nat.ModEq.pow_totient cop
  have unit : (4:ZMod d)^d.totient=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨d.totient,Nat.totient_pos.mpr pos,unit⟩).orderOf_pos

theorem class_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : third m ∣ third n ↔ n ≡ m [MOD period m] :=
  ThabitThirdResidueClass.exact_class hm hn (dvd_refl _) rfl (positive hm)

private theorem width {m n : ℕ} (hm : 0 < m) (lt : m < n) (dvd : third m ∣ third n) :
    (2*m-1)^2 ≤ 8*(2*n-1)+20*(2*m-1) := by
  have ep := Nat.two_pow_pos (2*m-1)
  have low := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show 2*m-1 < 2*n-1 by omega)
  have odd : Odd (2*n-1) := Nat.odd_iff.mpr (by omega)
  exact ThabitOddCoefficientDivisor.quadratic (a:=9) (e:=2*n-1) (u:=9) (L:=4)
    (Or.inr ⟨rfl,odd⟩) (by decide) (show third m+1=9*2^(2*m-1) by dsimp [third]; omega)
    (by dsimp [third]; omega) dvd (by decide)

theorem seed_range {m n k : ℕ} (hm : 0 < m) (lt : m < n) (dvd : third m ∣ third n)
    (hn : n < k^2) : m < 4*k+40 := by
  have h := width hm lt dvd
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [show 2*(j+1)-1=2*j+1 by omega] at h
  by_contra! ge
  have cmp := Nat.mul_le_mul ge ge
  have extra := Nat.mul_le_mul_right j (show 20 ≤ j by omega)
  nlinarith only [h,cmp,extra,hn,ge,Nat.sub_le (2*n) 1,Nat.zero_le (k*k)]

theorem tail_period {m : ℕ} (hm : 512 ≤ m) : m*(m/2+1) ≤ 4*period m := by
  let d := period m
  have pos := positive (m:=m) (by omega)
  have same : m+d ≡ m [MOD d] := by simp [Nat.ModEq]
  have dvd := (class_iff (m:=m) (n:=m+d) (by omega) (by omega)).mpr same
  have lim := width (by omega) (show m < m+d by dsimp [d]; omega) dvd
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  rw [hj,show 2*(j+1)-1=2*j+1 by omega] at lim
  have half := Nat.mul_le_mul_left m (show 2*(m/2) ≤ m by omega)
  have large := Nat.mul_le_mul_right j (show 64 ≤ j by omega)
  dsimp [d] at lim
  generalize de : period m = D at lim ⊢
  change m=j+1 at hj
  rw [hj] at half ⊢
  have big : 511 ≤ j := by omega
  rw [show 2*(j+1+D)-1=2*j+2*D+1 by omega] at lim
  nlinarith only [lim,half,large,big]

#print axioms positive
#print axioms class_iff
#print axioms seed_range
#print axioms tail_period
end ThabitThirdSeedPeriods
