import ThabitPrimeDivisorOrbit
import ThabitThirdFactor

/-! A single modulus detects small multiplicative orders for every prime divisor
of any of the three entries, independently of the size of that prime. -/
namespace ThabitCommonOrders
open ThabitLogarithmicEscape (product)
open ThabitArchivedSieve (pow2Mod)

def common (t : ℕ) := (2^t-1).gcd (9^t-1)

theorem divides_common {n p : ℕ} (hp : p.Prime) (big : 3<p) (hn : 7<n) (hit : p ∣ product n) :
    p ∣ common (orderOf (2:ZMod p)) := by
  let t := orderOf (2:ZMod p)
  have nine := (ThabitPrimeDivisorOrbit.occurs_iff hp big 0).mp ⟨n,by omega,hit⟩
  have cast {a : ℕ} (v : (a:ZMod p)^t=1) : p ∣ a^t-1 := by
    have m : a^t ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using v)
    exact m.symm.dvd'
  exact Nat.dvd_gcd (cast (a:=2) (pow_orderOf_eq_one (2:ZMod p)))
    (cast (a:=9) (by simpa [t] using nine))

def cover (M start len : ℕ) := (List.range len).all fun j => M % common (start+j) == 0

theorem covered {M start len t : ℕ} (verified : cover M start len=true) (lo : start≤t) (hi : t<start+len) : common t ∣ M := by
  have h := List.all_eq_true.mp verified (t-start) (List.mem_range.mpr (by omega))
  exact Nat.dvd_of_mod_eq_zero (by simpa [show start+(t-start)=t by omega] using h)

private def surrogate (M n : ℕ) :=
  let x := 3*pow2Mod M 26 (n-1)
  (x+M-1)*(2*x+M-1)*(2*x*x+M-1)

def misses (M n : ℕ) := (surrogate M n).gcd M == 1

private theorem product_congr {M n : ℕ} (hM : 0 < M) (hn : 0<n) (size : n-1<2^26) :
    surrogate M n ≡ product n [MOD M] := by
  let x := 3*pow2Mod M 26 (n-1)
  let y := 3*2^(n-1)
  have yPos : 0<y := by dsimp [y]; positivity
  have congr : x ≡ y [MOD M] := (ThabitThirdFactor.pow2Mod_spec M 26 _ size).mul_left 3
  have pred {a b : ℕ} (h : a ≡ b [MOD M]) (pos : 0<b) : a+M-1 ≡ b-1 [MOD M] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1≤a+M),Nat.sub_add_cancel pos]
    exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl a)).symm.trans h
  have v2 : 3*2^n=2*y := by
    dsimp [y]
    conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    ring
  have v3 : 9*2^(2*n-1)=2*y*y := by dsimp [y]; rw [show 2*n-1=(n-1)*2+1 by omega,pow_succ,pow_mul]; ring
  change (x+M-1)*(2*x+M-1)*(2*x*x+M-1) ≡ (y-1)*(3*2^n-1)*(9*2^(2*n-1)-1) [MOD M]
  rw [v2,v3]
  exact ((pred congr yPos).mul (pred (congr.mul_left 2) (by omega))).mul (pred ((congr.mul_left 2).mul congr) (by positivity))

/-- A certificate covers all prime factors of the three target integers, including
factors far above the numerical trial-division bound. -/
theorem order_gt {n p B M : ℕ} (hn : 7<n) (sz : n-1<2^26) (pos : 0 < M) (hp : p.Prime) (big : 3<p)
    (all : ∀ t, 0<t → t≤B → common t ∣ M) (res : misses M n=true) (hit : p ∣ product n) :
    B < orderOf (2:ZMod p) := by
  by_contra! small
  let _ : Fact p.Prime := ⟨hp⟩
  have nonzero : (2:ZMod p)≠0 := by
    intro z; have d : p ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using z)
    have := Nat.le_of_dvd (by decide : 0<2) d; omega
  have positive := (isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1,by omega,ZMod.pow_card_sub_one_eq_one nonzero⟩).orderOf_pos
  have dM := (divides_common hp big hn hit).trans (all _ positive small)
  have dh := ((product_congr pos (by omega) sz).dvd_iff dM).mpr hit
  have cop : Nat.Coprime (surrogate M n) M := by simpa [misses,Nat.Coprime] using res
  exact hp.not_dvd_one (cop ▸ Nat.dvd_gcd dh dM)

#print axioms divides_common
#print axioms covered
#print axioms order_gt
end ThabitCommonOrders
