import ThabitPrefix64FirstTwo

/-! Fermat compositeness certificates for the survivors of the divisor sieve
through exponent 65,536. Every individual test runs in the Lean kernel. -/
namespace ThabitPrefix64Remainder
open ThabitNumber (thabitNumber)

set_option exponentiation.threshold 140000
set_option maxRecDepth 250000
set_option maxHeartbeats 40000000

theorem at_50959 : ¬(thabitNumber 50958).Prime :=
  ThabitFastFermat.composite (k:=50958) (by decide +kernel)

theorem at_51727 : ¬(thabitNumber 51726).Prime :=
  ThabitFastFermat.composite (k:=51726) (by decide +kernel)

theorem at_55276 : ¬(thabitNumber 55275).Prime :=
  ThabitFastFermat.composite (k:=55275) (by decide +kernel)

theorem at_58591 : ¬(thabitNumber 58590).Prime :=
  ThabitFastFermat.composite (k:=58590) (by decide +kernel)

#print axioms at_58591
end ThabitPrefix64Remainder
