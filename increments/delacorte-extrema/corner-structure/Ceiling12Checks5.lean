import Ceiling12Data
namespace DelacorteRadialBound.Pack.Ceiling12
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem pass35 : (bank 35).check pins 256 :=
  shortcut (bank 35) rfl rfl (by decide +kernel)
end DelacorteRadialBound.Pack.Ceiling12
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass35
