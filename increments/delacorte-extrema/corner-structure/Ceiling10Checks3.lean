import Ceiling10Data
namespace DelacorteRadialBound.Pack.Ceiling10
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem pass21 : (bank 21).check pins 4 :=
  shortcut (bank 21) rfl rfl (by decide +kernel)
theorem pass22 : (bank 22).check pins 4 :=
  shortcut (bank 22) rfl rfl (by decide +kernel)
theorem pass23 : (bank 23).check pins 4 :=
  shortcut (bank 23) rfl rfl (by decide +kernel)
theorem pass24 : (bank 24).check pins 4 :=
  shortcut (bank 24) rfl rfl (by decide +kernel)
end DelacorteRadialBound.Pack.Ceiling10
#print axioms DelacorteRadialBound.Pack.Ceiling10.pass21
#print axioms DelacorteRadialBound.Pack.Ceiling10.pass22
#print axioms DelacorteRadialBound.Pack.Ceiling10.pass23
#print axioms DelacorteRadialBound.Pack.Ceiling10.pass24
