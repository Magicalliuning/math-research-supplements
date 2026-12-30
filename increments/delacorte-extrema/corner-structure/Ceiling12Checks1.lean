import Ceiling12Data
namespace DelacorteRadialBound.Pack.Ceiling12
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem pass7 : (bank 7).check pins 256 :=
  shortcut (bank 7) rfl rfl (by decide +kernel)
theorem pass8 : (bank 8).check pins 256 :=
  shortcut (bank 8) rfl rfl (by decide +kernel)
theorem pass9 : (bank 9).check pins 256 :=
  shortcut (bank 9) rfl rfl (by decide +kernel)
theorem pass10 : (bank 10).check pins 256 :=
  shortcut (bank 10) rfl rfl (by decide +kernel)
theorem pass11 : (bank 11).check pins 256 :=
  shortcut (bank 11) rfl rfl (by decide +kernel)
theorem pass12 : (bank 12).check pins 256 :=
  shortcut (bank 12) rfl rfl (by decide +kernel)
theorem pass13 : (bank 13).check pins 256 :=
  shortcut (bank 13) rfl rfl (by decide +kernel)
end DelacorteRadialBound.Pack.Ceiling12
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass7
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass8
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass9
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass10
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass11
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass12
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass13
