import ThabitPrefix64FirstTwo

/-! Fermat compositeness certificates for the survivors of the divisor sieve
through exponent 65,536. Every individual test runs in the Lean kernel. -/
namespace ThabitPrefix64Remainder
open ThabitNumber (thabitNumber)

set_option exponentiation.threshold 140000
set_option maxRecDepth 250000
set_option maxHeartbeats 40000000

theorem at_44639 : ¬(thabitNumber 44638).Prime :=
  ThabitFastFermat.composite (k:=44638) (by decide +kernel)

theorem at_45424 : ¬(thabitNumber 45423).Prime :=
  ThabitFastFermat.composite (k:=45423) (by decide +kernel)

theorem at_45784 : ¬(thabitNumber 45783).Prime :=
  ThabitFastFermat.composite (k:=45783) (by decide +kernel)

theorem at_47140 : ¬(thabitNumber 47139).Prime :=
  ThabitFastFermat.composite (k:=47139) (by decide +kernel)

#print axioms at_47140
end ThabitPrefix64Remainder
