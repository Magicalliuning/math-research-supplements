import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-!
# A limitation of residue tests on unrestricted Beal bases

For each modulus and lower bound there is a single pairwise coprime triple
above the bound satisfying the equation modulo that modulus for *all* Beal
exponents. A common multiple handles any prescribed finite set of moduli.
-/

namespace BealCongruenceWitness

/-- With `a` a multiple of `m`, take the other bases to be `a+1` and `2*a+1`. -/
theorem arbitrary_modulus (m bound : ℕ) (hm : 0 < m) :
    ∃ a b c : ℕ, bound < a ∧ a < b ∧ b < c ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      ∀ x y z : ℕ, 2 < x → 2 < y → 2 < z → a ^ x + b ^ y ≡ c ^ z [MOD m] := by
  let k := bound + 2
  let a := m * k
  let b := a + 1
  let c := a + b
  have hab : a.Coprime b := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hac : a.Coprime c := Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := Nat.coprime_add_self_right.mpr hab.symm
  have ha : a ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr ⟨k, rfl⟩
  have hb : b ≡ 1 [MOD m] := by simpa [b] using ha.add (Nat.ModEq.refl 1)
  have hc : c ≡ 1 [MOD m] := by simpa [c] using ha.add hb
  have hl : k ≤ a := by simpa [a] using Nat.mul_le_mul_right k hm
  have hbound : bound < a := by dsimp [k] at hl; omega
  refine ⟨a, b, c, hbound, by dsimp [b]; omega, by dsimp [c]; omega, hab, hac, hbc, ?_⟩
  intro x y z hx _ _
  have hx0 : x ≠ 0 := by omega
  simpa [zero_pow hx0] using ((ha.pow x).add (hb.pow y)).trans (by simpa [zero_pow hx0] using (hc.pow z).symm)

end BealCongruenceWitness
