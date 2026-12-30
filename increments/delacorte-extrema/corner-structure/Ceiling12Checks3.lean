import Ceiling12Data
namespace DelacorteRadialBound.Pack.Ceiling12
open Finset DelacorteRadialBound.Pack.Nested
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000
theorem pass21 : (bank 21).check pins 256 :=
  shortcut (bank 21) rfl rfl (by decide +kernel)
theorem pass22 : (bank 22).check pins 256 :=
  shortcut (bank 22) rfl rfl (by decide +kernel)
theorem pass23 : (bank 23).check pins 256 :=
  shortcut (bank 23) rfl rfl (by decide +kernel)
theorem pass24 : (bank 24).check pins 256 :=
  shortcut (bank 24) rfl rfl (by decide +kernel)
theorem pass25 : (bank 25).check pins 256 :=
  shortcut (bank 25) rfl rfl (by decide +kernel)
theorem pass26 : (bank 26).check pins 256 :=
  shortcut (bank 26) rfl rfl (by decide +kernel)
theorem pass27 : (bank 27).check pins 256 :=
  shortcut (bank 27) rfl rfl (by decide +kernel)
end DelacorteRadialBound.Pack.Ceiling12
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass21
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass22
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass23
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass24
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass25
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass26
#print axioms DelacorteRadialBound.Pack.Ceiling12.pass27
