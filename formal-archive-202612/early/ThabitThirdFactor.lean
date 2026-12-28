import ThabitArchivedSieve
import ThabitPrimeSieve

/-! Short certificates for a divisor specifically of the third member of Thābit's rule. -/
namespace ThabitThirdFactor
open ThabitArchivedSieve (pow2Mod)
open ThabitPrimeSieve (third)

/-- The bounded binary power used by the divisor and order checkers. -/
theorem pow2Mod_spec (d bits e : ℕ) (small : e<2^bits) : pow2Mod d bits e ≡ 2^e [MOD d] := by
  induction bits generalizing e with
  | zero => have eq : e=0 := by simpa using small
            subst e; simp [pow2Mod,Nat.ModEq]
  | succ b ih =>
    have half : e/2<2^b := by rw [pow_succ] at small; omega
    have step :=  ih (e/2) half
    have split : e = e/2+e/2+e%2 := by omega
    apply (Nat.mod_modEq ..).trans
    conv_rhs => rw [split,pow_add,pow_add]
    by_cases h : e%2=1
    · simpa [h] using (step.mul step).mul_right (2:ℕ)
    · simpa [h,show e%2=0 by omega] using step.mul step

def test (row : ℕ × ℕ) : Bool :=
  let (n,d) := row
  decide (32≤n ∧ n<2^25 ∧ 1<d ∧ d<2^32) && (9*pow2Mod d 26 (2*n-1))%d==1

/-- Both properness and the exact divisibility follow from the checker's Boolean result. -/
theorem proper {n d : ℕ} (h : test (n,d)=true) : 1<d ∧ d<third n ∧ d ∣ third n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hn,lim,hd,size⟩,pass⟩ := h
  have e : 2*n-1<2^26 := by omega
  have min : (2:ℕ)^32 ≤ 2^(2*n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hd,by unfold third; omega,?_⟩
  have modEq : 9*pow2Mod d 26 (2*n-1) ≡ 1 [MOD d] := by
    change _%d=1%d; rwa [Nat.mod_eq_of_lt hd]
  exact (((pow2Mod_spec d 26 (2*n-1) e).mul_left 9).symm.trans modEq).symm.dvd'

theorem excluded {n d : ℕ} (h : test (n,d)=true) : ¬ThabitIntervalSieve.Triple n := by
  intro prime; have v := proper h
  exact Nat.not_prime_of_dvd_of_lt v.2.2 v.1 v.2.1 prime.2.2

#print axioms proper
#print axioms excluded
end ThabitThirdFactor
