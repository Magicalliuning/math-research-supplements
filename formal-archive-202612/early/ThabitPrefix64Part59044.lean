import ThabitPrefix64FirstTwo

/-! Fermat compositeness certificates for the survivors of the divisor sieve
through exponent 65,536. Every individual test runs in the Lean kernel. -/
namespace ThabitPrefix64Remainder
open ThabitNumber (thabitNumber)

set_option exponentiation.threshold 140000
set_option maxRecDepth 250000
set_option maxHeartbeats 40000000

theorem at_59044 : ¬(thabitNumber 59043).Prime :=
  ThabitFastFermat.composite (k:=59043) (by decide +kernel)

theorem at_59347 : ¬(thabitNumber 59346).Prime :=
  ThabitFastFermat.composite (k:=59346) (by decide +kernel)

theorem at_60400 : ¬(thabitNumber 60399).Prime :=
  ThabitFastFermat.composite (k:=60399) (by decide +kernel)

theorem at_60787 : ¬(thabitNumber 60786).Prime :=
  ThabitFastFermat.composite (k:=60786) (by decide +kernel)

#print axioms at_60787
end ThabitPrefix64Remainder
