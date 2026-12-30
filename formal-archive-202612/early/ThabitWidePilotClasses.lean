import ThabitThirdResidueClass

/-! Seven independently verifiable factors above 2^32 from the March 2019
candidate list, with their exact exponent residue classes. -/
namespace ThabitWidePilotClasses
open ThabitPrimeSieve (third)

def rows : List (ℕ × ℕ × ℕ) := [
  (26986156, 4423018207, 2211509103),
  (27942460, 4298135447, 12868669),
  (28372319, 4369206607, 728201101),
  (28930535, 4437620569, 13529331),
  (29180827, 4533622111, 119305845),
  (29943019, 4298287039, 716381173),
  (30757051, 4365825889, 545728236)]

private def test (row : ℕ × ℕ × ℕ) :=
  let (n,d,t) := row
  ThabitThirdWideFactor.test 26 33 (n,d) && ThabitThirdResidueClass.orderTest d t && decide (0 < n ∧ 0 < t ∧ d < 2^33)

set_option maxRecDepth 400000
set_option maxHeartbeats 10000000
private theorem checked : rows.all test=true := by decide +kernel

/-- Every positive exponent in the specified class produces the given divisor;
outside the class the divisor never occurs. -/
theorem all_positions {a d t n : ℕ} (mem : (a,d,t)∈rows) (hn : 0 < n) : d ∣ third n ↔ n ≡ a [MOD t] := by
  have h := List.all_eq_true.mp checked (a,d,t) mem
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ThabitThirdResidueClass.exact_class h.2.1 hn (ThabitThirdWideFactor.proper h.1.1).2.2
    (ThabitThirdResidueClass.order_of_test h.1.2) h.2.2.1

theorem excluded {a d t n : ℕ} (mem : (a,d,t)∈rows) (hn : 17≤n) (res : n≡a [MOD t]) : ¬ThabitIntervalSieve.Triple n := by
  have h := List.all_eq_true.mp checked (a,d,t) mem
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have size : (2:ℕ)^33≤2^(2*n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have proper := ThabitThirdWideFactor.proper h.1.1
  have bound : d<third n := by unfold third; omega
  exact fun prime => Nat.not_prime_of_dvd_of_lt ((all_positions mem (by omega)).mpr res) proper.1 bound prime.2.2

#print axioms all_positions
#print axioms excluded
end ThabitWidePilotClasses
