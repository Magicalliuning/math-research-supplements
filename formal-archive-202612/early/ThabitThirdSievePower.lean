import ThabitThirdOrbit

/-! A prime can be discarded by finding any exponent that returns 4 to 1
but does not return 18 to 1. The test needs no factorization of `p-1`. -/
namespace ThabitThirdSievePower
open ThabitPrimeSieve (third)

theorem necessary {n p h : ℕ} (hp : p.Prime) (big : 3<p) (hn : 7<n)
    (hit : p ∣ third n) (one : (4:ZMod p)^h=1) : (18:ZMod p)^h=1 := by
  have base := (ThabitThirdOrbit.occurs hp big 0).mp ⟨n,by omega,hit⟩
  obtain ⟨j,eq⟩ := orderOf_dvd_iff_pow_eq_one.mpr one
  rw [eq,pow_mul,base,one_pow]

/-- Even one such witness rules out the prime at all positive search positions. -/
theorem unavailable {p h : ℕ} (hp : p.Prime) (big : 3<p) (four : (4:ZMod p)^h=1)
    (eighteen : (18:ZMod p)^h≠1) {n : ℕ} (hn : 7<n) : ¬p ∣ third n :=
  fun hit => eighteen (necessary hp big hn hit four)

#print axioms unavailable
end ThabitThirdSievePower
