import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import BealCubeGapEight

namespace BealPowerTwoCubes

def Additive (a b d : ℕ) : Prop := a+b=d ∨ a+d=b ∨ b+d=a

/-- The parts of Bennett–Chen–Dahmen–Yazdani, Proposition 7 (Kraus),
used here. The third base is positive and the two cube roots are signed. -/
def Kraus : Prop := ∀ (a b : ℤ) (c n : ℕ), a ≠ 0 → b ≠ 0 → 0 < c →
  a.natAbs.Coprime b.natAbs → 2 < n → a^3+b^3 = (c:ℤ)^n →
  3 ∣ c ∧ ¬ 4 ∣ a.natAbs*b.natAbs

theorem natural_constraints (known : Kraus) {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (cop : a.Coprime b) (hn : 2 < n) (h : Additive (a^3) (b^3) (c^n)) :
    3 ∣ c ∧ ¬ 4 ∣ a*b := by
  rcases h with h | h | h
  · exact known a b c n (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne') hc cop hn
      (by exact_mod_cast h)
  · have e : (a:ℤ)^3 + (c:ℤ)^n = (b:ℤ)^3 := by exact_mod_cast h
    simpa using known (-(a:ℤ)) b c n (by simp [ha.ne']) (by exact_mod_cast hb.ne') hc
      (by simpa using cop) hn (by nlinarith only [e])
  · have e : (b:ℤ)^3 + (c:ℤ)^n = (a:ℤ)^3 := by exact_mod_cast h
    simpa using known a (-(b:ℤ)) c n (by exact_mod_cast ha.ne') (by simp [hb.ne']) hc
      (by simpa using cop) hn (by nlinarith only [e])

/-- Allows all three placements of the power of two. -/
theorem two_other_cubes (known : Kraus) {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (cop : a.Coprime b) (hk : 2 < k) : ¬ Additive (a^3) (b^3) (2^k) := by
  intro h
  have hd := (natural_constraints known ha hb (by decide) cop hk h).1
  omega

theorem exponent_three (known : Kraus) {b c k n : ℕ} (ob : b % 2 = 1) (hc : 0 < c)
    (hk : 2 < k) (hn : 2 < n) (cub : ∃ d : ℕ, 2^k = d^3)
    (h : Additive (2^k) (b^3) (c^n)) : k = 3 ∧ 3 ∣ c := by
  obtain ⟨d,hd⟩ := cub
  have val := congrArg (fun z : ℕ => z.factorization 2) hd
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self, mul_one] at val
  let j := d.factorization 2
  have kj : k = 3*j := val
  have two : 2^k = ((2:ℕ)^j)^3 := by rw [kj, ← pow_mul, Nat.mul_comm 3 j]
  rw [two] at h
  have cop : (2:ℕ).Coprime b := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  obtain ⟨hd3,no4⟩ := natural_constraints known (Nat.pow_pos (by decide : 0 < 2)) (by omega) hc
    (cop.pow_left j) hn h
  refine ⟨?_, hd3⟩
  by_contra wrong
  have large : 2 ≤ j := by omega
  exact no4 (dvd_mul_of_dvd_left (pow_dvd_pow 2 large) b)

private theorem swap {u v w : ℕ} (h : Additive u v w) : Additive u w v := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ((add_comm w v).trans h))

private theorem rotate {u v w : ℕ} (h : Additive u v w) : Additive v w u := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl ((add_comm ..).trans h))
  · exact Or.inr (Or.inr ((add_comm ..).trans h))
  · exact Or.inl h

private theorem coprime_odd_terms {u v k : ℕ} (odd : Odd u) (h : Additive (2^k) u v) :
    u.Coprime v := by
  apply Nat.coprime_of_dvd
  intro p hp pu pv
  have d : p ∣ (2:ℕ)^k := by
    rcases h with e | e | e
    · exact (Nat.dvd_add_iff_left pu).mpr (e ▸ pv)
    · exact (Nat.dvd_add_iff_left pv).mpr (e ▸ pu)
    · exact e ▸ dvd_add pu pv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)
  exact odd.not_two_dvd_nat pu

def Cube (a : ℕ) : Prop := ∃ r : ℕ, a = r^3

/-- The fixed-eight exclusion suffices for every power of two, in all three
placements, when at least two of the term values are cubes. -/
theorem at_most_one_cube (known : Kraus) (nagell : BealCubeGapEight.Nagell)
    {b c k y z : ℕ} (ob : Odd b) (oc : Odd c) (hk : 2 < k) (hy : 2 < y) (hz : 2 < z)
    (eqn : Additive (2^k) (b^y) (c^z)) :
    ¬ ((Cube (2^k) ∧ Cube (b^y)) ∨ (Cube (2^k) ∧ Cube (c^z)) ∨ (Cube (b^y) ∧ Cube (c^z))) := by
  have fixed {a d m n : ℕ} (oa : Odd a) (od : Odd d) (hn : 2 < n)
      (eqn' : Additive (2^k) (a^m) (d^n)) (hk3 : Cube (2^k)) (ha3 : Cube (a^m)) : False := by
    obtain ⟨v,hv⟩ := ha3
    have ov := (Nat.odd_pow_iff (by decide : 3 ≠ 0)).mp (hv ▸ oa.pow (n := m))
    rw [hv] at eqn'
    obtain ⟨rfl,hd⟩ := exponent_three known (Nat.odd_iff.mp ov) od.pos hk hn hk3 eqn'
    obtain ⟨left,right,middle⟩ := BealCubeGapEight.fixed_eight nagell ov hd hn
    rcases eqn' with h | h | h
    · exact left h
    · exact middle h
    · exact right h
  rintro (⟨h₂,hb⟩ | ⟨h₂,hc⟩ | ⟨⟨u,hu⟩,⟨v,hv⟩⟩)
  · exact fixed ob oc hz eqn h₂ hb
  · exact fixed oc ob hy (swap eqn) h₂ hc
  · have prim := coprime_odd_terms (ob.pow (n := y)) eqn
    rw [hu,hv] at prim eqn
    have hu' := (Nat.odd_pow_iff (by decide : 3 ≠ 0)).mp (hu ▸ ob.pow (n := y))
    have hv' := (Nat.odd_pow_iff (by decide : 3 ≠ 0)).mp (hv ▸ oc.pow (n := z))
    rw [Nat.coprime_pow_left_iff (by decide : 0 < 3), Nat.coprime_pow_right_iff (by decide : 0 < 3)] at prim
    exact two_other_cubes known hu'.pos hv'.pos prim hk (rotate eqn)

#print axioms exponent_three
#print axioms two_other_cubes
#print axioms at_most_one_cube
end BealPowerTwoCubes
