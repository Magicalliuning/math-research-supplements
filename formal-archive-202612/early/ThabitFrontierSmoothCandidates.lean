import ThabitFrontierSmoothSieve
import ThabitBoundary3Through5012287

/-! Smoothness tests for the three possibilities near five million and eight
individual exponents near twenty-six million. -/
namespace ThabitFrontierSmoothCandidates
open ThabitIntervalSieve (Triple)
open ThabitSmallSmoothFactors (small)
open ThabitLogarithmicEscape (product)
open ThabitSmoothDivisorSums (Smooth)
open ArithmeticFunction

def selected : List ℕ := [5007491,5010191,5011204,26139959,26140324,26141848,26143019,26144467,26145916,26146687,26306567]

private def D := small.prod
private def res (a e : ℕ) := a*ThabitArchivedSieve.pow2Mod D 27 e+D-1
private def value (n : ℕ) := res 3 (n-1)*res 3 n*res 9 (2*n-1)
private theorem entry {a e : ℕ} (ap : 0 < a) (lim : e < 2^27) : res a e ≡ a*2^e-1 [MOD D] := by
  apply Nat.ModEq.add_right_cancel' 1
  have dp : 0 < D := by decide +kernel
  rw [res,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (Nat.mul_pos ap (Nat.two_pow_pos e))]
  exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)).symm.trans ((ThabitThirdFactor.pow2Mod_spec D 27 e lim).mul_left a)

private theorem checked : selected.all (fun n => decide (35 ≤ n ∧ n ≤ 42500000 ∧ (value n).Coprime D)) = true := by decide +kernel

theorem pointwise {n : ℕ} (mem : n ∈ selected) : Triple n ↔ Smooth (sigma 1 (product n)) := by
  obtain ⟨lo,hi,test⟩ := of_decide_eq_true (List.all_eq_true.mp checked n mem)
  have eq : value n ≡ product n [MOD D] := ((entry (a:=3) (e:=n-1) (by decide) (by omega)).mul (entry (a:=3) (e:=n) (by decide) (by omega))).mul (entry (a:=9) (e:=2*n-1) (by decide) (by omega))
  apply ThabitFrontierSmoothSieve.pointwise (by omega) (by omega)
  intro p mp hit
  have d := Nat.dvd_gcd hit (show p ∣ D from List.dvd_prod mp)
  change (value n).gcd D=1 at test
  rw [←eq.gcd_eq,test] at d
  have := (ThabitSmallSmoothFactors.sizes mp).1
  have := Nat.le_of_dvd (by decide : 0 < 1) d
  omega

theorem boundary_iff : (∃ n, 5000000 ≤ n ∧ n ≤ 5012287 ∧ Triple n) ↔
    ∃ n ∈ ThabitBoundary3Through5012287.remaining, Smooth (sigma 1 (product n)) := by
  have covered : ThabitBoundary3Through5012287.remaining.all (fun n => decide (5000000 ≤ n ∧ n ≤ 5012287 ∧ n ∈ selected))=true := by decide +kernel
  constructor
  · rintro ⟨n,lo,hi,hp⟩
    have m := ThabitBoundary3Through5012287.candidates lo hi hp
    have h := of_decide_eq_true (List.all_eq_true.mp covered _ m)
    exact ⟨n,m,(pointwise h.2.2).mp hp⟩
  · rintro ⟨n,m,sm⟩
    have ⟨lo,hi,h⟩ := of_decide_eq_true (List.all_eq_true.mp covered _ m)
    exact ⟨n,lo,hi,(pointwise h).mpr sm⟩

#print axioms boundary_iff
#print axioms pointwise
end ThabitFrontierSmoothCandidates
