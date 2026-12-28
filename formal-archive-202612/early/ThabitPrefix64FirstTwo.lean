import ThabitFastFermat

/-! Fermat compositeness certificates for the survivors of the divisor sieve
through exponent 65,536. Every individual test runs in the Lean kernel. -/
namespace ThabitPrefix64FirstTwo
open ThabitNumber (thabitNumber)

set_option exponentiation.threshold 140000
set_option maxRecDepth 250000
set_option maxHeartbeats 40000000

theorem at_33967 : ¬(thabitNumber 33966).Prime :=
  ThabitFastFermat.composite (k:=33966) (by decide +kernel)

theorem at_34276 : ¬(thabitNumber 34275).Prime :=
  ThabitFastFermat.composite (k:=34275) (by decide +kernel)

#print axioms at_33967
#print axioms at_34276
end ThabitPrefix64FirstTwo
