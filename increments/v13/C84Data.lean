import Dual

/- Coefficients from Liuning Peng, case 84 in the 2026-12-12 data.
https://gist.github.com/Magicalliuning/6d54f71fb8e9b816896f052b8c7ccf47
Integer square identities checked directly in Lean. -/
namespace V13.Registry.C84
open V13.Gram

def arrows : List (Term 9) :=
  [(one 1,one 1-one 0),
   (one 2,one 2-one 0),
   (one 3,one 3-one 2),
   (one 4,one 4-one 2),
   (one 5,one 5-one 4),
   (one 6,one 6-one 5),
   (one 7,one 7-one 6),
   (one 8,one 8-one 7)]
def d0 : Row 9 := ![16,1,10,1,6,5,3,2,2]
def t : ℤ := 0

end V13.Registry.C84
