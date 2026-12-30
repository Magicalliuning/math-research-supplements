import FormalConjectures.Wikipedia.BealConjecture
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Checking Beal's conjecture on primitive sums

Taking the gcd of the nonzero prime valuations determines exactly which
positive integers can occur as terms. One is handled separately since it is
a power for every positive exponent and its set of prime factors is empty.
-/

namespace BealValuations

def exponentGcd (n : ℕ) : ℕ := n.primeFactors.gcd (fun p => n.factorization p)

def eligible (n : ℕ) : Prop := n = 1 ∨ 3 ≤ exponentGcd n

private theorem kth_power_iff {n k : ℕ} (hn : n ≠ 0) :
    (∃ a : ℕ, n = a ^ k) ↔ k ∣ exponentGcd n := by
  constructor
  · rintro ⟨a, rfl⟩
    apply Finset.dvd_gcd_iff.mpr
    intro p _
    rw [Nat.factorization_pow]
    exact ⟨a.factorization p, by simp⟩
  · intro hd
    let factors := n.factorization.mapRange (· / k) (Nat.zero_div k)
    let a := factors.prod (· ^ ·)
    have primeSupport (p) (hp : p ∈ factors.support) : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
    refine ⟨a, Nat.eq_of_factorization_eq hn (by simp [a, factors]) ?_⟩
    intro p
    have hp : k ∣ n.factorization p := by
      by_cases hm : p ∈ n.factorization.support
      · exact Finset.dvd_gcd_iff.mp hd p hm
      · simp [Finsupp.notMem_support_iff.mp hm]
    dsimp [a]
    rw [Nat.factorization_pow, Nat.prod_pow_factorization_eq_self primeSupport]
    simp [factors, Nat.mul_div_cancel' hp]

theorem eligible_iff {n : ℕ} (hn : 0 < n) :
    eligible n ↔ ∃ a k : ℕ, 0 < a ∧ 2 < k ∧ n = a ^ k := by
  constructor
  · rintro (rfl | h)
    · exact ⟨1, 3, by decide, by decide, by decide⟩
    · obtain ⟨a, ha⟩ := (kth_power_iff hn.ne').mpr (dvd_refl (exponentGcd n))
      have hpos : 0 < a := by
        by_contra! hz
        have : a = 0 := by omega
        simp [this, zero_pow (show exponentGcd n ≠ 0 by omega)] at ha
        omega
      exact ⟨a, exponentGcd n, hpos, h, ha⟩
  · rintro ⟨a, k, _, hk, he⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    apply Or.inr
    have hpos : 0 < exponentGcd n := by
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
      have hval : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hm
      exact Nat.pos_of_ne_zero (fun h0 => hval (Finset.gcd_eq_zero_iff.mp h0 p hm))
    exact le_trans hk (Nat.le_of_dvd hpos ((kth_power_iff hn.ne').mp ⟨a, he⟩))

/-- Completeness for the exact upstream proposition, including a summand equal to one. -/
theorem beal_iff : BealConjecture.bealConjecture ↔
    ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → eligible u → eligible v → ¬ eligible (u + v) := by
  constructor
  · intro H u v hu hv huv eu ev es
    obtain ⟨a, x, ha, hx, hax⟩ := (eligible_iff hu).mp eu
    obtain ⟨b, y, hb, hy, hby⟩ := (eligible_iff hv).mp ev
    obtain ⟨c, z, hc, hz, hcz⟩ := (eligible_iff (by omega : 0 < u + v)).mp es
    have hcop : a.Coprime b := by
      rw [hax, hby, Nat.coprime_pow_left_iff (by omega : 0 < x), Nat.coprime_pow_right_iff (by omega : 0 < y)] at huv
      exact huv
    have hG := H ha.ne' hb.ne' hc.ne' hx hy hz (by simpa [hax, hby] using hcz)
    let G := Finset.gcd {a, b, c} id
    have ga : G ∣ a := Finset.gcd_dvd (f := id) (by simp : a ∈ ({a, b, c} : Finset ℕ))
    have gb : G ∣ b := Finset.gcd_dvd (f := id) (by simp : b ∈ ({a, b, c} : Finset ℕ))
    exact (Nat.not_coprime_of_dvd_of_dvd hG ga gb) hcop
  · intro screening a b c x y z ha hb hc hx hy hz eqn
    by_contra! bad
    have hab : a.Coprime b := by
      by_contra h
      obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hpc : p ∣ c := hp.dvd_of_dvd_pow (eqn ▸ dvd_add (hpa.trans (dvd_pow_self a (by omega : x ≠ 0)))
        (hpb.trans (dvd_pow_self b (by omega : y ≠ 0))))
      have hG : p ∣ Finset.gcd {a, b, c} id := by
        apply Finset.dvd_gcd_iff.mpr
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      have gpos : 0 < Finset.gcd {a, b, c} id :=
        Nat.pos_of_ne_zero (fun h0 => ha (Finset.gcd_eq_zero_iff.mp h0 a (by simp)))
      have := Nat.le_of_dvd gpos hG
      have := hp.two_le
      omega
    have hu : 0 < a ^ x := Nat.pow_pos (Nat.pos_of_ne_zero ha)
    have hv : 0 < b ^ y := Nat.pow_pos (Nat.pos_of_ne_zero hb)
    apply screening (a ^ x) (b ^ y) hu hv ((hab.pow_left x).pow_right y)
      ((eligible_iff hu).mpr ⟨a, x, Nat.pos_of_ne_zero ha, hx, rfl⟩)
      ((eligible_iff hv).mpr ⟨b, y, Nat.pos_of_ne_zero hb, hy, rfl⟩)
    exact (eligible_iff (by omega : 0 < a ^ x + b ^ y)).mpr ⟨c, z, Nat.pos_of_ne_zero hc, hz, eqn⟩

end BealValuations
