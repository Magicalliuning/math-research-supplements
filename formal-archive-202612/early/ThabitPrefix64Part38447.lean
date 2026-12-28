import ThabitPrefix64FirstTwo

/-! Fermat compositeness certificates for the survivors of the divisor sieve
through exponent 65,536. Every individual test runs in the Lean kernel. -/
namespace ThabitPrefix64Remainder
open ThabitNumber (thabitNumber)

set_option exponentiation.threshold 140000
set_option maxRecDepth 250000
set_option maxHeartbeats 40000000

theorem at_38447 : ¬(thabitNumber 38446).Prime :=
  ThabitFastFermat.composite (k:=38446) (by decide +kernel)

theorem at_40327 : ¬(thabitNumber 40326).Prime :=
  ThabitFastFermat.composite (k:=40326) (by decide +kernel)

theorem at_41767 : ¬(thabitNumber 41766).Prime :=
  ThabitFastFermat.composite (k:=41766) (by decide +kernel)

theorem at_43055 : ¬(thabitNumber 43054).Prime :=
  ThabitFastFermat.composite (k:=43054) (by decide +kernel)

#print axioms at_43055
end ThabitPrefix64Remainder
