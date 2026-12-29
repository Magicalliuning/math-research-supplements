import CoreCap
import CoreBeams
namespace Wave.SOS

/- A product whose second vector is a homogeneous linear function of the
   Schmidt coordinates. The check is sufficient for perpendicularity. -/
structure LinearDuo where
  x : Triple
  m : T3 → Triple

def ly (p : LinearDuo) (b : Triple) : Triple := fun i => dotZ b (fun j => p.m j i)
def offZ (p : LinearDuo) (i j : T3) :=
  p.x i * p.m j i + p.x j * p.m i j
def orthoZ (p : LinearDuo) : Bool :=
  decide (p.x 0*p.m 0 0=0 ∧ p.x 1*p.m 1 1=0 ∧ p.x 2*p.m 2 2=0 ∧
    offZ p 0 1=0 ∧ offZ p 0 2=0 ∧ offZ p 1 2=0)
def rim (i j : T3) (p c : Int) : LinearDuo :=
  ⟨edgeZ i j c p, fun r => edgeZ i j (p*unitZ r j) (-c*unitZ r i)⟩
def sameZ (a b : Triple) : Bool := decide (a 0=b 0 ∧ a 1=b 1 ∧ a 2=b 2)
def spoke (s : Triple) (c : Int) (v : Triple) : LinearDuo :=
  let x := three (s 0) (s 1) c
  ⟨x, fun r =>
    if sameZ s v then crossZ (three 0 0 (c*unitZ r 0)) v
    else mixZ (unitZ r) x v⟩

inductive Low where
  | spectral
  | minor (D : Triple)
  | fixed (i j : T9)
  | vary (i : T9) (p : LinearDuo)
open Low
def lows : List Low :=
  [spectral] ++ triples.map minor ++ (distinctIJ.flatMap fun i =>
    distinctIJ.map (fixed i) ++ (pairIJ.flatMap fun j =>
      ([(1,1),(2,1),(1,2)] : List (Int × Int)).map fun c =>
        vary i (rim j.1 j.2 c.1 c.2)))
def nonneg3 (D : Triple) : Bool := decide (0≤D 0 ∧ 0≤D 1 ∧ 0≤D 2)
def lowOK : Low → Bool
  | spectral => true
  | minor D => nonneg3 D
  | fixed i j => decide (i.1≠i.2 ∧ j.1≠j.2)
  | vary i p => decide (i.1≠i.2) && orthoZ p
abbrev High := LinearDuo × Angle
def highs : List High :=
  (pairIJ.flatMap fun ij => fixed5.flatMap fun pc =>
    [1,2].map fun u => (rim ij.1 ij.2 pc.1 pc.2,side ij.2 u)) ++
  (seeds3.flatMap fun s => ([1,2] : List Int).flatMap fun c =>
    seeds7.flatMap fun v => angles4.map fun u => (spoke s c v,u))
def usableLow := lows.filter lowOK
def usableHigh := highs.filter fun t => orthoZ t.1
def lastOnly (k : Nat) (D : Triple) := decide (k≠5 ∧ D 0=0 ∧ D 1=0)

def lowForm (k : Nat) (d t : Int) (b : Triple) : Low → Form
  | spectral => specG d t t b
  | minor D =>
    if lastOnly k D then timesF (dotZ b b) (minorF (three 0 0 1) D)
    else minorF b D
  | fixed i j => timesF (dotZ b b)
     (pairF (unitZ i.1) (unitZ i.2) (unitZ j.1) (unitZ j.2) bare)
  | vary i p => pairF (unitZ i.1) (unitZ i.2) p.x (ly p b) bare
def highForm (b : Triple) (t : High) :=
  pairF t.1.x (ly t.1 b) t.1.x (ly t.1 b) t.2

def fieldN (k : Nat) := if k=5 then 2 else 4
def normWeight (k : Nat) (b : Triple) : Int :=
  if k=5 then dotZ b b else dotZ b b*dotZ b b
def fieldTests (k : Nat) (d t : Int) (b : Triple) : List Form :=
  let h := usableLow.map (lowForm k d t b)
  if k=5 then h else h.map (timesF (dotZ b b)) ++ usableHigh.map (highForm b)
end Wave.SOS
