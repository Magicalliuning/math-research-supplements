import ThabitWindowAfter162399

/-! On the complete certified list of 115 possible exponents, a single
1098-bit modulus certifies that every small smooth-successor divisor is absent. -/
namespace ThabitWindowSmoothCandidates
open ThabitIntervalSieve (Triple)
open ThabitSmallSmoothFactors (small)
open ThabitWindowAfter162399 (remaining)
open ThabitLogarithmicEscape (product)
open ThabitSmoothDivisorSums (Smooth)
open ArithmeticFunction

private def D := small.prod
private def res (a e : ℕ) := a*ThabitArchivedSieve.pow2Mod D 20 e+D-1
private def value (n : ℕ) := res 3 (n-1)*res 3 n*res 9 (2*n-1)
private theorem entry {a e : ℕ} (ap : 0 < a) (lim : e < 2^20) : res a e ≡ a*2^e-1 [MOD D] := by
  apply Nat.ModEq.add_right_cancel' 1
  have dp : 0 < D := by decide +kernel
  rw [res,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (Nat.mul_pos ap (Nat.two_pow_pos e))]
  exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)).symm.trans ((ThabitThirdFactor.pow2Mod_spec D 20 e lim).mul_left a)

private theorem checked : remaining.all (fun n => decide (35 ≤ n ∧ n ≤ 393216 ∧ (value n).Coprime D)) = true := by decide +kernel

theorem pointwise {n : ℕ} (mem : n ∈ remaining) : Triple n ↔ Smooth (sigma 1 (product n)) := by
  obtain ⟨lo,hi,test⟩ := of_decide_eq_true (List.all_eq_true.mp checked n mem)
  have eq : value n ≡ product n [MOD D] := ((entry (a:=3) (e:=n-1) (by decide) (by omega)).mul (entry (a:=3) (e:=n) (by decide) (by omega))).mul (entry (a:=9) (e:=2*n-1) (by decide) (by omega))
  apply ThabitWindowSmoothSieve.pointwise (by omega) (by omega)
  intro p mp hit
  have d := Nat.dvd_gcd hit (show p ∣ D from List.dvd_prod mp)
  change (value n).gcd D=1 at test
  rw [←eq.gcd_eq,test] at d
  have := (ThabitSmallSmoothFactors.sizes mp).1
  have := Nat.le_of_dvd (by decide : 0 < 1) d
  omega

theorem exists_iff : (∃ n, 7 < n ∧ n ≤ 393216 ∧ Triple n) ↔ ∃ n ∈ remaining, Smooth (sigma 1 (product n)) := by
  constructor
  · rintro ⟨n,lo,hi,hp⟩
    have m := ThabitWindowAfter162399.candidates lo hi hp
    exact ⟨n,m,(pointwise m).mp hp⟩
  · rintro ⟨n,m,sm⟩
    obtain ⟨lo,hi,_⟩ := of_decide_eq_true (List.all_eq_true.mp checked n m)
    exact ⟨n,by omega,hi,(pointwise m).mpr sm⟩

#print axioms exists_iff
end ThabitWindowSmoothCandidates
