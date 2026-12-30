import ThabitPrefix64FirstTwo

/-! Fermat compositeness certificates for the survivors of the divisor sieve
through exponent 65,536. Every individual test runs in the Lean kernel. -/
namespace ThabitPrefix64Remainder
open ThabitNumber (thabitNumber)

set_option exponentiation.threshold 140000
set_option maxRecDepth 250000
set_option maxHeartbeats 40000000

theorem at_48451 : ¬(thabitNumber 48450).Prime :=
  ThabitFastFermat.composite (k:=48450) (by decide +kernel)

theorem at_48751 : ¬(thabitNumber 48750).Prime :=
  ThabitFastFermat.composite (k:=48750) (by decide +kernel)

theorem at_48991 : ¬(thabitNumber 48990).Prime :=
  ThabitFastFermat.composite (k:=48990) (by decide +kernel)

theorem at_50011 : ¬(thabitNumber 50010).Prime :=
  ThabitFastFermat.composite (k:=50010) (by decide +kernel)

#print axioms at_50011
end ThabitPrefix64Remainder
