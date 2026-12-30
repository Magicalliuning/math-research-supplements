import Ceiling12Data
namespace DelacorteRadialBound.Pack.Ceiling12
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem pass0 : (bank 0).check pins 256 :=
  shortcut (bank 0) rfl rfl (by decide +kernel)
theorem pass1 : (bank 1).check pins 256 :=
  shortcut (bank 1) rfl rfl (by decide +kernel)
theorem pass2 : (bank 2).check pins 256 :=
  shortcut (bank 2) rfl rfl (by decide +kernel)
theorem pass3 : (bank 3).check pins 256 :=
  shortcut (bank 3) rfl rfl (by decide +kernel)
theorem pass4 : (bank 4).check pins 256 :=
  shortcut (bank 4) rfl rfl (by decide +kernel)
theorem pass5 : (bank 5).check pins 256 :=
  shortcut (bank 5) rfl rfl (by decide +kernel)
theorem pass6 : (bank 6).check pins 256 :=
  shortcut (bank 6) rfl rfl (by decide +kernel)
end DelacorteRadialBound.Pack.Ceiling12
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass0
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass1
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass2
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass3
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass4
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass5
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass6
