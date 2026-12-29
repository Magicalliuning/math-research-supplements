import CorePolar
namespace Wave.SOS

structure Site where
  x : Int
  y : Int
  z : Int
  w : WeightsZ
  deriving Inhabited
def siteZ (v : Site) : Triple := three v.x v.y v.z
def digitsOf (s : String) := (s.splitOn " ").map fun t => t.toInt?.getD 0
def readSite (s : String) : Site :=
  match digitsOf s with
  | x::y::z::l => ⟨x,y,z,l.take 15,l.drop 15⟩
  | _ => default
def sitesOf (s : String) := ((s.splitOn "\n").map readSite).toArray
abbrev Guide := Std.HashMap Int (Nat × Nat × Nat)
def guideOf (s : String) : Guide :=
  (s.splitOn "\n").foldl (fun M t => match digitsOf t with
    | [h,x,y,z] => M.insert h (x.toNat,y.toNat,z.toNat)
    | _ => M) {}
def keyZ (a b c : Triple) := 4096*(a 1+b 1+c 1)+a 2+b 2+c 2

abbrev DataPoint := Triple × Column
def cloud (k : Nat) (d t fee : Int) (V : Array Site) : Array DataPoint :=
  let F := stencilTable k d t fee
  V.map fun v => (siteZ v,preCol (fieldN k) F v.w)
def matchPiece (n : Nat) (a b c : Triple) (A B C : DataPoint) :=
  sameZ a A.1 && sameZ b B.1 && sameZ c C.1 && verifiedTri n a b c A.2 B.2 C.2
def tryPiece (n : Nat) (W : Array DataPoint) (M : Guide) (a b c : Triple) : Bool :=
  match M[keyZ a b c]? with
  | some (i,j,l) =>
    match W[i]?, W[j]?, W[l]? with
    | some A, some B, some C => matchPiece n a b c A B C
    | _,_,_ => false
  | _ => false
end Wave.SOS
