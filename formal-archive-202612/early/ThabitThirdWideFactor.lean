import ThabitThirdFactor

/-! Divisors with a configurable size bound, including factors above 2^32. -/
namespace ThabitThirdWideFactor
open ThabitArchivedSieve (pow2Mod)
open ThabitPrimeSieve (third)

def test (bits width : ℕ) (row : ℕ × ℕ) : Bool :=
  let (n,d) := row
  decide (1<d ∧ d<2^width ∧ width≤2*n-1 ∧ 2*n-1<2^bits) && (9*pow2Mod d bits (2*n-1))%d==1

theorem proper {bits width n d : ℕ} (h : test bits width (n,d)=true) : 1<d ∧ d<third n ∧ d ∣ third n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hd,lim,mag,exp⟩,res⟩ := h
  have large : 2^width≤(2:ℕ)^(2*n-1) := Nat.pow_le_pow_right (by decide) mag
  have eq : 9*pow2Mod d bits (2*n-1) ≡ 1 [MOD d] := by
    change _%d=1%d; rwa [Nat.mod_eq_of_lt hd]
  exact ⟨hd,by unfold third; omega,(((ThabitThirdFactor.pow2Mod_spec d bits _ exp).mul_left 9).symm.trans eq).symm.dvd'⟩

theorem excluded {bits width n d : ℕ} (h : test bits width (n,d)=true) : ¬ ThabitIntervalSieve.Triple n := by
  obtain ⟨hd,lt,dv⟩ := proper h
  intro prime; exact Nat.not_prime_of_dvd_of_lt dv hd lt prime.2.2

/-- An explicit factor in the search interval above 2^32. -/
theorem at_29943019 : 4298287039 ∣ third 29943019 ∧ ¬ThabitIntervalSieve.Triple 29943019 := by
  have h : test 26 33 (29943019,4298287039)=true := by decide +kernel
  exact ⟨(proper h).2.2,excluded h⟩

#print axioms proper
#print axioms at_29943019
end ThabitThirdWideFactor
