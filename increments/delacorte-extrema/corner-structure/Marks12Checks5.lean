import Marks12Data
namespace DelacorteRadialBound.Pack.Marks12
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem pass35 : (bank 35).check pins 4 :=
  shortcut (bank 35) rfl rfl (by decide +kernel)
end DelacorteRadialBound.Pack.Marks12
#print axioms DelacorteRadialBound.Pack.Marks12.pass35
