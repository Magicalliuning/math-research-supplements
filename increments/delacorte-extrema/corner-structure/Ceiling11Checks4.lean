import Ceiling11Data
namespace DelacorteRadialBound.Pack.Ceiling11
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem pass28 : (bank 28).check pins 4 :=
  shortcut (bank 28) rfl rfl (by decide +kernel)
theorem pass29 : (bank 29).check pins 4 :=
  shortcut (bank 29) rfl rfl (by decide +kernel)
end DelacorteRadialBound.Pack.Ceiling11
#print axioms DelacorteRadialBound.Pack.Ceiling11.pass28
#print axioms DelacorteRadialBound.Pack.Ceiling11.pass29
