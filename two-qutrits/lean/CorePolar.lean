import CorePrep
namespace Wave.SOS
def timesIndex (e : Powers) (i : T3) : Nat := three e.1 e.2.1 e.2.2 i
def lowerIndex (e : Powers) (i : T3) : Powers :=
  three (e.1-1,e.2.1,e.2.2) (e.1,e.2.1-1,e.2.2) (e.1,e.2.1,e.2.2-1) i
def slope (e : Powers) (i : T3) (v : Triple) :=
  Int.ofNat (timesIndex e i) * ipow v (lowerIndex e i)
def dots (a b c p : Triple) := three (dotZ a p) (dotZ b p) (dotZ c p)
def contribution (a b c : Triple) (i : T3) (C : Column) (e : Powers) :=
  C.map fun p => (slope e i (dots a b c p.1),p.2)
def coefficients (a b c : Triple) (A B C : Column) (e : Powers) :=
   contribution a b c 0 A e ++ contribution a b c 1 B e ++ contribution a b c 2 C e

def gather (W : List (Int × Picture)) : Canvas := fun x =>
  W.foldl (fun v p => v+p.1*item p.2 x) 0
def verifiedTri (n : Nat) (a b c : Triple) (A B C : Column) : Bool :=
  (chooseN (n+1)).all fun f =>
    let w := (coefficients a b c A B C f.1).filter (fun y => decide (y.1 ≠ 0))
    test (gather w)
end Wave.SOS
