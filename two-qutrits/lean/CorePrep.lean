import CoreField
namespace Wave.SOS
abbrev WeightsZ := List Int × List Int
abbrev Stencils := Ink × List Ink × List Ink
def startForm (fee : Int) : Form := baseF (fee*10^19) ++ timesF (-(10^24)) (traceF true)
def rawStencils (k : Nat) (d t fee : Int) (b : Triple) : Stencils :=
  let w := normWeight k b
  (project k (timesF w (startForm fee)),
   projList.map fun f => project k (timesF w f),
   (fieldTests k d t b).map (project k))
def stencilTable (k : Nat) (d t fee : Int) : List Stencils :=
  (pts (fieldN k)).map (rawStencils k d t fee)

def mixPaint (v : Picture) (u : List Int) (L : List Ink) : Picture :=
  (u.zip L).foldl (fun q w => paint q w.1 w.2) v
def negative (y : List Int) := y.map fun a => -absZ a
def nodePic (u : WeightsZ) (l : Stencils) : Picture :=
  mixPaint (mixPaint (paint black 1 l.1) u.1 l.2.1) (negative u.2) l.2.2
def blend (u : List (Int × Picture)) : Picture :=
  Vector.ofFn (fun i => (u.map fun p => p.1*p.2.get i).sum)
abbrev Column := List (Triple × Picture)
def rayCol (n : Nat) (A : List Picture) : Column :=
  (beams n).map fun p => (p.1,blend (p.2.zip A))
def preCol (n : Nat) (F : List Stencils) (u : WeightsZ) : Column :=
  rayCol n (F.map (nodePic u))
end Wave.SOS
