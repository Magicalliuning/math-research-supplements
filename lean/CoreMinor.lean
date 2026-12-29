import CoreProd
namespace Wave.SOS
def skip (b c : T3) : T3 :=
  if b≠0 ∧ c≠0 then 0 else if b≠1 ∧ c≠1 then 1 else 2
def eps (b c : T3) : Int :=
  if b=c then 0 else if (b.val+1)%3=c.val then 1 else -1

abbrev Square := (T3 × T3) × (T3 × T3)
abbrev Oct := Square × Square
def seq4 : List Square := loc9.flatMap fun i => loc9.map fun j => (i,j)
def seq8 : List Oct := seq4.flatMap fun i => seq4.map fun j => (i,j)
def edgeA (q : Bool) (p : Oct) :=
   Xc (ax q p.2.1.1 p.1.1.1) (ax q p.2.1.2 p.1.2.1)
def edgeB (q : Bool) (p : Oct) :=
   Xc (ax q p.2.2.1 p.1.1.2) (ax q p.2.2.2 p.1.2.2)
def sign8 (p : Oct) := eps p.1.1.1 p.1.1.2 * eps p.1.2.1 p.1.2.2
def need8 (p : Oct) := decide
  (sign8 p ≠ 0 ∧ charge (edgeA false p) + charge (edgeB false p) = 0)
def yes8 : List Oct := seq8.filter need8
def lead (p : Oct) := skip p.1.1.1 p.1.1.2
def trail (p : Oct) := skip p.1.2.1 p.1.2.2
def entry8 (b D : Triple) (p : Oct) :=
  sign8 p * b (lead p) * b (trail p) * D (lead p) * D p.2.1.2 * D p.2.2.2
def single8 (b D : Triple) (q : Bool) (p : Oct) : Form :=
  mono (entry8 b D p) (edgeA q p) (edgeB q p)
def areaF (b D : Triple) (q : Bool) : Form := tsumF yes8 (single8 b D q)
def minorF (b D : Triple) : Form := areaF b D false ++ areaF b D true
def digits : List Int := [0,1,2,4]
def triples : List Triple := digits.flatMap fun a => digits.flatMap fun b =>
  (digits.filter fun c => decide (a=4 ∨ b=4 ∨ c=4)).map fun c => three a b c

end Wave.SOS
