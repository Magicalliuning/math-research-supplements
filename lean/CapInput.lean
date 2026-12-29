import CapCover
namespace Wave.Edge

def parseInts (s : String) : List ℤ := (s.splitOn " ").map (fun a => a.toInt?.getD 0)
def parseCap (s : String) : CapRow :=
  match parseInts s with
  | a :: b :: c :: r :: l => ⟨![a,b,c],r,l.take 21,l.drop 21⟩
  | _ => default
def capData (s : String) := (s.splitOn "\n").map parseCap

def band41 : Band := ⟨82,94,1⟩
def band42 : Band := ⟨94,100,1⟩
def band50 : Band := ⟨750,780,755⟩
def band51 : Band := ⟨780,795,788⟩
def band52 : Band := ⟨795,801,806⟩
def band53 : Band := ⟨801,805,821⟩
def band54 : Band := ⟨805,808,835⟩
def band55 : Band := ⟨808,811,847⟩
def band56 : Band := ⟨811,813,854⟩
def band57 : Band := ⟨813,920,1000⟩
def band58 : Band := ⟨920,1000,1000⟩
end Wave.Edge

