import ThabitPrefix64FirstTwo

/-! Fermat compositeness certificates for the survivors of the divisor sieve
through exponent 65,536. Every individual test runs in the Lean kernel. -/
namespace ThabitPrefix64Remainder
open ThabitNumber (thabitNumber)

set_option exponentiation.threshold 140000
set_option maxRecDepth 250000
set_option maxHeartbeats 40000000

theorem at_63700 : ¬(thabitNumber 63699).Prime :=
  ThabitFastFermat.composite (k:=63699) (by decide +kernel)

theorem at_65467 : ¬(thabitNumber 65466).Prime :=
  ThabitFastFermat.composite (k:=65466) (by decide +kernel)

#print axioms at_65467
end ThabitPrefix64Remainder
