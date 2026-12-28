import ThabitPellRanks

/-! A smooth part of `p+2` separates the possible orders of a prime factor of
`2*p*(p+2)+1` passing the long Pell test. -/
namespace ThabitPellRoughOrder
open ThabitPellRanks

/-- If the order cannot divide the extracted small part, it contains a prime
above the complete trial-factor cutoff of the remaining cofactor. -/
theorem large_order_factor {p s c B d : ℕ} (hp : p.Prime) (big : B<p)
    (hs : p+2=s*c) (hc : ∀ l, l.Prime → l ≤ B → ¬l ∣ c)
    (hd : d.Prime) (hdr : d ∣ 2*p*(p+2)+1)
    (full : 2*p*(p+2)+1 ∣ ThabitPellTest.pellTrace (p*(p+2)))
    (odd : Odd p) (miss : ¬d ∣ rankTerm s) :
    ∃ l : ℕ, l.Prime ∧ B<l ∧ l ∣ orderOf (((2*p+1:ℕ):ZMod d)^2) ∧ l ∣ d-1 := by
  let _ : Fact d.Prime := ⟨hd⟩
  let q : ZMod d := ((2*p+1:ℕ):ZMod d)
  let t := orderOf (q^2)
  have hodd : Odd (p+2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
  have pw := (ThabitPellTest.divisor_iff hdr (odd.mul hodd)).mp (hdr.trans full)
  have td : t ∣ p*(p+2) := orderOf_dvd_of_pow_eq_one (by simpa only [q,←pow_mul] using pw : (q^2)^(p*(p+2))=1)
  have ts : ¬ t ∣ s := fun h => miss ((rankTerm_iff hd hdr).mpr h)
  have T := Nat.mul_pos hp.pos (show 0 < p+2 by omega)
  have pos := Nat.pos_of_dvd_of_pos td T
  have nonzero : q^2≠0 := by intro h; have H : (q^2)^t=1 := pow_orderOf_eq_one (q^2); rw [h,zero_pow pos.ne'] at H; exact zero_ne_one H
  have groupOrder : t ∣ d-1 := ZMod.orderOf_dvd_card_sub_one nonzero
  change ∃ l : ℕ, l.Prime ∧ B<l ∧ l ∣ t ∧ l ∣ d-1
  by_contra h
  have cop : t.Coprime (p*c) := by
    apply Nat.coprime_of_dvd
    intro l hl hlt hlpc
    have le : l ≤ B := by by_contra! bigger; exact h ⟨l,hl,bigger,hlt,hlt.trans groupOrder⟩
    rcases hl.dvd_mul.mp hlpc with hlp | hlc
    · have := (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp; omega
    · exact hc l hl le hlc
  have de : t ∣ (p*c)*s := by rw [hs] at td; convert td using 1; ring
  exact ts (cop.dvd_of_dvd_mul_left de)

#print axioms large_order_factor
end ThabitPellRoughOrder
