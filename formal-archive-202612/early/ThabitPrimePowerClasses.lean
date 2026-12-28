import ThabitFactor385480
import Mathlib.NumberTheory.Multiplicity

/-! A nonsingular factor in an exponential progression lifts to precisely one
residue at every prime power. The proof uses lifting the exponent and a
permutation of the residues of the normalized difference. -/
namespace ThabitPrimePowerClasses

private theorem returns {p g : ℕ} [Fact p.Prime] (odd : Odd p) (big : 1 < g)
    (one : g ≡ 1 [MOD p]) (simple : ¬p^2 ∣ g-1) (j d : ℕ) :
    1 ≡ g^d [MOD p^(j+1)] ↔ p^j ∣ d := by
  by_cases zero : d=0
  · simp [zero,Nat.ModEq.refl]
  have pr : p.Prime := Fact.out
  have hd := (Nat.modEq_iff_dvd' big.le).mp one.symm
  have cop : ¬p ∣ g := fun h => pr.not_dvd_one (one.dvd_iff (dvd_refl p) |>.mp h)
  have nonzero : g-1 ≠ 0 := by omega
  have val : padicValNat p (g-1)=1 := by
    have le := (padicValNat_dvd_iff_le nonzero).mp (show p^1 ∣ g-1 by simpa using hd)
    have lt := mt (padicValNat_dvd_iff_le nonzero).mpr simple
    omega
  have raised := padicValNat.pow_sub_pow odd big hd cop zero
  rw [one_pow,val] at raised
  have pos : 1 < g^d := one_lt_pow' big zero
  rw [Nat.modEq_iff_dvd' pos.le,padicValNat_dvd_iff_le (by omega : g^d-1 ≠ 0),raised,padicValNat_dvd_iff_le zero]
  omega

private theorem keys {p A g : ℕ} [Fact p.Prime] (odd : Odd p) (big : 1 < g)
    (seed : A ≡ 1 [MOD p]) (one : g ≡ 1 [MOD p]) (simple : ¬p^2 ∣ g-1) (j k l : ℕ) :
    A*g^k ≡ A*g^l [MOD p^(j+1)] ↔ k ≡ l [MOD p^j] := by
  have pr : p.Prime := Fact.out
  have base (t : ℕ) : A*g^t ≡ 1 [MOD p] := by simpa using seed.mul (one.pow t)
  have ordered (s d : ℕ) : A*g^s ≡ A*g^(s+d) [MOD p^(j+1)] ↔ s ≡ s+d [MOD p^j] := by
    have cop := pr.coprime_iff_not_dvd.mpr (fun h => pr.not_dvd_one (((base s).dvd_iff (dvd_refl p)).mp h))
    rw [pow_add g s d,←Nat.mul_assoc A (g^s) (g^d),Nat.modEq_iff_dvd' (Nat.le_add_right s d),Nat.add_sub_cancel_left]
    constructor
    · intro h
      exact (returns odd big one simple j d).mp (Nat.ModEq.cancel_left_of_coprime (cop.pow_left (j+1)) (by simpa only [mul_one] using h))
    · intro h
      simpa only [mul_one] using ((returns odd big one simple j d).mpr h).mul_left (A*g^s)
  by_cases h : k≤l
  · simpa only [Nat.add_sub_of_le h] using ordered k (l-k)
  · have h' : l≤k := by omega
    rw [Nat.ModEq.comm (a:=A*g^k),Nat.ModEq.comm (a:=k)]
    simpa only [Nat.add_sub_of_le h'] using ordered l (k-l)

/-- On the progression indexed by k, the entire p^(j+1) obstruction is
one residue modulo p^j, for arbitrary j including zero. -/
theorem unique_lift {p A g : ℕ} [Fact p.Prime] (odd : Odd p) (apos : 0 < A) (big : 1 < g)
    (seed : A ≡ 1 [MOD p]) (one : g ≡ 1 [MOD p]) (simple : ¬p^2 ∣ g-1) (j : ℕ) :
    ∃! r : Fin (p^j), ∀ k : ℕ, p^(j+1) ∣ A*g^k-1 ↔ k ≡ r.val [MOD p^j] := by
  have pr : p.Prime := Fact.out
  have pos (k : ℕ) : 0 < A*g^k := Nat.mul_pos apos (pow_pos (by omega) k)
  let q (k : ℕ) := (A*g^k-1)/p
  have times (k : ℕ) : p*q k + 1 = A*g^k := by
    have h : A*g^k ≡ 1 [MOD p] := by simpa using seed.mul (one.pow k)
    have dv := (Nat.modEq_iff_dvd' (pos k)).mp h.symm
    dsimp [q]; rw [Nat.mul_div_cancel' dv,Nat.sub_add_cancel (pos k)]
  have norm (k l : ℕ) : q k ≡ q l [MOD p^j] ↔ k ≡ l [MOD p^j] := by
    rw [←keys odd big seed one simple j k l,←times k,←times l]
    rw [pow_succ',Nat.ModEq.add_iff_right (Nat.ModEq.refl 1),Nat.ModEq.mul_left_cancel_iff' pr.ne_zero]
  let f (k : Fin (p^j)) : Fin (p^j) := ⟨q k.val % p^j,Nat.mod_lt _ (pow_pos pr.pos _)⟩
  have inject : Function.Injective f := by
    intro k l h
    have eq := (norm k l).mp (congrArg Fin.val h)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt k.isLt,Nat.mod_eq_of_lt l.isLt] using eq)
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective inject (⟨0,pow_pos pr.pos _⟩ : Fin (p^j))
  have root : q r.val ≡ 0 [MOD p^j] := by simpa only [Nat.ModEq,Nat.zero_mod] using congrArg Fin.val hr
  have spec (k : ℕ) : p^(j+1) ∣ A*g^k-1 ↔ k ≡ r.val [MOD p^j] := by
    have eq : A*g^k-1 = p*q k := by have h := times k; omega
    rw [eq,pow_succ',Nat.mul_dvd_mul_iff_left pr.pos,←Nat.modEq_zero_iff_dvd,←norm k r.val]
    exact ⟨fun h => h.trans root.symm,fun h => h.trans root⟩
  refine ⟨r,spec,?_⟩
  intro s hs
  have same := (hs r.val).mp ((spec r.val).mpr (Nat.ModEq.refl _))
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt r.isLt,Nat.mod_eq_of_lt s.isLt] using same.symm)

#print axioms unique_lift
end ThabitPrimePowerClasses
