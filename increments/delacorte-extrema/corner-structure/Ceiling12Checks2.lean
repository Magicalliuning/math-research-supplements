import Ceiling12Data
namespace DelacorteRadialBound.Pack.Ceiling12
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem pass14 : (bank 14).check pins 256 :=
  shortcut (bank 14) rfl rfl (by decide +kernel)
theorem pass15 : (bank 15).check pins 256 :=
  shortcut (bank 15) rfl rfl (by decide +kernel)
theorem pass16 : (bank 16).check pins 256 :=
  shortcut (bank 16) rfl rfl (by decide +kernel)
theorem pass17 : (bank 17).check pins 256 :=
  shortcut (bank 17) rfl rfl (by decide +kernel)
theorem pass18 : (bank 18).check pins 256 :=
  shortcut (bank 18) rfl rfl (by decide +kernel)
theorem pass19 : (bank 19).check pins 256 :=
  shortcut (bank 19) rfl rfl (by decide +kernel)
theorem pass20 : (bank 20).check pins 256 :=
  shortcut (bank 20) rfl rfl (by decide +kernel)
end DelacorteRadialBound.Pack.Ceiling12
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass14
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass15
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass16
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass17
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass18
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass19
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass20
