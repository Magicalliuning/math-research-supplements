import Init
/- Integer diagnostic on C. Mattioni, V14_integer.json, CC BY 4.0.
https://doi.org/10.5281/zenodo.24286668
Only the new capacity test, using the published coordinates and known facets. -/
namespace RealCheck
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
def faces : List (Nat × Nat × Nat) := [
  (1, 3, 2), (1, 2, 4), (1, 5, 3), (1, 4, 6), (2, 3, 4), (3, 5, 4),
  (4, 5, 6), (5, 7, 6), (6, 7, 8), (6, 8, 13), (7, 9, 8), (8, 9, 10),
  (8, 10, 11), (8, 11, 12), (8, 12, 13), (9, 11, 10), (9, 12, 11), (9, 13, 12)]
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
def high (i : Nat) : Bool :=
  decide (50*dot (centered 0) (centered i) + dot (centered 0) (centered 0) < 0)
def first (i : Nat) : Bool :=
  decide (i ≠ 0 ∧ dot (centered 0) (centered i) ≥ dot (centered i) (centered i))
def six (t : Nat × Nat × Nat) := (det (ray t.1) (ray t.2.1) (ray t.2.2)).natAbs
def highCost (t : Nat × Nat × Nat) :=
  six t * ((high t.1).toNat + (high t.2.1).toNat + (high t.2.2).toNat)
def mass := (faces.map six).sum
def demand := (faces.map highCost).sum
def allHigh (t : Nat × Nat × Nat) := high t.1 && high t.2.1 && high t.2.2
def cone := ((faces.filter allHigh).map six).sum
theorem checkDemand :
    (List.range 14).filter first = [1,13] ∧
    (List.range 14).filter high = [4,5,6,7,8,9,10] ∧
    mass = 90438831 ∧ demand = 246281564 ∧ 272*mass < 100*demand ∧
    faces.filter allHigh = [(4,5,6), (5,7,6), (6,7,8), (7,9,8), (8,9,10)] ∧
    cone = 73352741 ∧ 81*mass < 100*cone := by
  decide +kernel
#print axioms checkDemand
end RealCheck
