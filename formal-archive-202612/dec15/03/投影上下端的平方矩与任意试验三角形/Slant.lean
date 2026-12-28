import Init
/- Integer diagnostic on C. Mattioni, V14_integer.json, CC BY 4.0.
https://doi.org/10.5281/zenodo.24286668
Projection of the root-to-7 chord, using the published coordinates and known centroid. -/
namespace Slant
abbrev Pt := Int × Int × Int
def v : Nat → Pt
  | 0 => (-4, 1000, -1)
  | 1 => (-477, 638, -3)
  | 2 => (-633, 344, -2)
  | 3 => (-657, 62, -4)
  | 4 => (-577, -182, 5)
  | 5 => (-432, -355, -11)
  | 6 => (-242, -454, 13)
  | 7 => (181, -490, -12)
  | 8 => (359, -426, 12)
  | 9 => (518, -295, -6)
  | 10 => (630, -103, 5)
  | 11 => (670, 128, 3)
  | 12 => (626, 374, 2)
  | _ => (474, 636, 2)
def centered (i : Nat) : Pt :=
  let p := v i
  (361755324*p.1+948565765,361755324*p.2.1-351349436,361755324*p.2.2-24043586)
def dot (p q : Pt) := p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2
def ray (i : Nat) : Pt :=
  let p := v i
  (p.1+4,p.2.1-1000,p.2.2+1)
def det (p q r : Pt) : Int :=
  p.1*(q.2.1*r.2.2-q.2.2*r.2.1) + p.2.1*(q.2.2*r.1-q.1*r.2.2)
  + p.2.2*(q.1*r.2.1-q.2.1*r.1)
abbrev E := Nat × Nat
def D := dot (centered 0) (centered 0)
def X (i : Nat) := -dot (centered 0) (centered i)
def orient (i j k : Nat) := det (ray 7)
  ((v j).1-(v i).1,(v j).2.1-(v i).2.1,(v j).2.2-(v i).2.2)
  ((v k).1-(v i).1,(v k).2.1-(v i).2.1,(v k).2.2-(v i).2.2)
def ids := List.range 14
def side (i j : Nat) := decide (0 < orient i j 0) &&
  ids.all (fun k => decide (0 ≤ orient i j k))
def rim : List E := [(9,13),(13,12),(12,11),(11,10),(10,8),(8,6),(6,4),(4,3),(3,5)]
def cost (i j : Nat) : Int :=
  let a := min (X i) (X j)
  let b := max (X i) (X j)
  let t := if 3*a ≥ D then 2*D else if 2*b+a ≥ D then 3*(D-a) else 6*(D-a-b)
  let v := min (6*a) t
  let w := min (6*b) t
  (6*D)^2 + v^2 + w^2 + (v+w-6*D)^2
def avgNum := (rim.map (fun e => orient e.1 e.2 0 *cost e.1 e.2)).sum
def total := (rim.map (fun e => orient e.1 e.2 0)).sum
def avgDen := total*12*(6*D)^2

def full : List E := [(0,9),(9,13),(13,12),(12,11),(11,10),(10,8),
  (8,6),(6,4),(4,3),(3,5),(5,0)]
def isFacet (e : E) : Bool :=
  (ids.erase 7).all (fun k => k == e.1 || k == e.2 || decide (0 < orient e.1 e.2 k))
theorem contour :
    0 < D ∧ (ids.all (fun i => decide (X i ≤ X 7))) = true ∧
    ((ids.erase 0).all (fun i => decide (0 ≤ 3*X i+5*X 7))) = true ∧
    full.all isFacet = true ∧ full.filter (fun e => side e.1 e.2) = rim := by
  decide +kernel
theorem sample :
    total = 75241983 ∧ 13053*avgDen < 100000*avgNum ∧
    100000*avgNum < 13054*avgDen ∧ 24175*D^2 < 100000*(X 7)^2 ∧
    100000*(X 7)^2 < 24176*D^2 ∧
    46*(12*(6*D)^2) < 100*cost 13 12 := by
  decide +kernel
#print axioms contour
#print axioms sample
end Slant
