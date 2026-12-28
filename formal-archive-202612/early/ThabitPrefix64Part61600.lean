import ThabitPrefix64FirstTwo

/-! Fermat compositeness certificates for the survivors of the divisor sieve
through exponent 65,536. Every individual test runs in the Lean kernel. -/
namespace ThabitPrefix64Remainder
open ThabitNumber (thabitNumber)

set_option exponentiation.threshold 140000
set_option maxRecDepth 250000
set_option maxHeartbeats 40000000

theorem at_61600 : ¬(thabitNumber 61599).Prime :=
  ThabitFastFermat.composite (k:=61599) (by decide +kernel)

theorem at_62207 : ¬(thabitNumber 62206).Prime :=
  ThabitFastFermat.composite (k:=62206) (by decide +kernel)

theorem at_63179 : ¬(thabitNumber 63178).Prime :=
  ThabitFastFermat.composite (k:=63178) (by decide +kernel)

theorem at_63604 : ¬(thabitNumber 63603).Prime :=
  ThabitFastFermat.composite (k:=63603) (by decide +kernel)

#print axioms at_63604
end ThabitPrefix64Remainder
