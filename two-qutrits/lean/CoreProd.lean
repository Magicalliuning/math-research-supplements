import CoreInt
namespace Wave.SOS

def co4 (a b : Nat) : Int :=
  if a%4=b%4 then 1 else if a%2=b%2 then -1 else 0
abbrev Angle := T3 → Nat
def ang (u : Angle) (i : T9) := u i.1 + u i.2
def co (u : Angle) (i j : T9) := co4 (ang u i) (ang u j)
def bare : Angle := fun _ => 0
def three {R : Type} (a b c : R) (i : T3) : R := if i=0 then a else if i=1 then b else c
def amp (x y : Triple) (i : T9) := x i.1*y i.2
def entryAmp (x y : Triple) (u : Angle) (i j : T9) := amp x y i * amp x y j * co u i j

abbrev BinPair := (T9 × T9) × (T9 × T9)
def admissible (p : BinPair) : Bool :=
  decide (charge (Xc p.1.1 p.1.2) + charge (Xc p.2.1 p.2.2) = 0)
def entire : List BinPair := pairs9.flatMap fun p => pairs9.map fun q => (p,q)
def active := entire.filter admissible
def printPair (x y z r : Triple) (u : Angle) (p : BinPair) : Form :=
  mono (entryAmp x y bare p.1.1 p.1.2 * entryAmp z r u p.2.1 p.2.2)
    (Xc p.1.1 p.1.2) (Xc p.2.1 p.2.2)
def pairF (x y z r : Triple) (u : Angle) : Form :=
  tsumF active (printPair x y z r u)

end Wave.SOS
