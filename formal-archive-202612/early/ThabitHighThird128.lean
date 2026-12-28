import ThabitThirdFactor

/-! Proper divisors of the third term for additional exponents from the March 2019
PrimeGrid input. The prime search in this block covers 96,000,001 through 128,000,001. -/
namespace ThabitHighThird128

def rows : List (ℕ × ℕ) := [
  (26723347, 110499671), (27025451, 109564327), (27263051, 102385793), (27441739, 103955353), (27605071, 105385207),
  (28037467, 114875561), (28169011, 108941297), (28409668, 103444183), (28618240, 118604281), (28906027, 114776351),
  (29148208, 98707529), (29252107, 99852617), (29358287, 114542017), (29489380, 111922303), (29499580, 100852897),
  (29680927, 117078161), (29824351, 118695047), (29834747, 106586033), (29939707, 99604031), (29996527, 125172833),
  (30151699, 126047743), (30163679, 111787327), (30350311, 100861207), (30800771, 106154423), (31060387, 122176057),
  (31431571, 98166329), (31618819, 114504263), (31645264, 118309991)]

private theorem checked : rows.all ThabitThirdFactor.test = true := by decide +kernel

theorem proper {n d : ℕ} (h : (n,d) ∈ rows) : 1<d ∧ d<ThabitPrimeSieve.third n ∧ d ∣ ThabitPrimeSieve.third n :=
  ThabitThirdFactor.proper (List.all_eq_true.mp checked _ h)

theorem excluded {n d : ℕ} (h : (n,d) ∈ rows) : ¬ThabitIntervalSieve.Triple n :=
  ThabitThirdFactor.excluded (List.all_eq_true.mp checked _ h)

theorem count : rows.length=28 := by decide +kernel

#print axioms proper
#print axioms excluded
#print axioms count
end ThabitHighThird128
