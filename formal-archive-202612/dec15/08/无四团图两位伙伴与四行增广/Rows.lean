import Std
set_option autoImplicit false
namespace Rows

def Pairs (R : Bool → Bool → Prop) :=
  (∀ i, ¬ (R i false ∧ R i true)) ∧ (∀ j, ¬ (R false j ∧ R true j))

theorem next {r : Bool → Prop} (h : ¬(r false ∧ r true)) : ∃ x, ¬r x := by
  by_cases a : r false
  · exact ⟨true,fun b => h ⟨a,b⟩⟩
  · exact ⟨false,a⟩

/-- No choice around the triangle forces both entries of the first list
    to have conflicts on the second list. Permute the columns for the rest. -/
theorem complete (R S T : Bool → Bool → Prop)
    (s : Pairs S) (t : Pairs T)
    (blocked : ∀ x y z, R x y ∨ S y z ∨ T z x) (x : Bool) :
    ∃ y, R x y := by
  obtain ⟨z,hz⟩ := next (r := fun z => T z x) (t.2 x)
  obtain ⟨y,hy⟩ := next (r := fun y => S y z) (s.2 z)
  exact ⟨y, ((blocked x y z).resolve_right (fun u => u.elim hy hz))⟩

/-- Once conflicts on the first two interfaces are numbered by equality,
    the last must contain equal pairs as well. -/
theorem consistent (R S T : Bool → Bool → Prop)
    (r : ∀ x y, R x y → x=y) (s : ∀ x y, S x y → x=y)
    (blocked : ∀ x y z, R x y ∨ S y z ∨ T z x) (x : Bool) :
    T x x := by
  rcases blocked x (!x) x with h|h|h
  · have bad := r _ _ h
    cases x <;> contradiction
  · have bad := s _ _ h
    cases x <;> contradiction
  · exact h

/-- In a two-by-two table, a partial matching plus one cell leaves a gap. -/
theorem spare (R S : Bool → Bool → Prop)
    (r : Pairs R) (s : ∀ i j k l, S i j → S k l → i=k) :
    ∃ i j, ¬R i j ∧ ¬S i j := by
  obtain ⟨a,ha⟩ := next (r.1 false)
  obtain ⟨b,hb⟩ := next (r.1 true)
  by_cases h : S false a
  · exact ⟨true,b,hb,fun g => Bool.false_ne_true (s _ _ _ _ h g)⟩
  · exact ⟨false,a,ha,h⟩

def edge (u v : Nat) := (min u v, max u v)
def tri (x y z : Nat) := [edge x y, edge x z, edge y z]
def oldRow (p : Nat) :=
  tri 12 p (p+1) ++ tri 13 (p+1) (p+2) ++ tri 14 p (p+2)
-- Rows are numbered in path order 2,0,1,3.
def oldEdges := oldRow 0 ++ oldRow 3 ++ oldRow 6 ++ oldRow 9
def localRows := tri 0 1 2 ++ tri 3 4 5 ++ tri 6 7 8 ++ tri 9 10 11
def vertical (i : Nat) := [edge i (i+3), edge (i+3) (i+6), edge (i+6) (i+9)]
def freeEdges := vertical 0 ++ vertical 1 ++ vertical 2
def column (i a b : Nat) :=
  tri a i (i+3) ++ tri b (i+3) (i+6) ++ tri a (i+6) (i+9)
def incoming := localRows ++ column 0 12 14 ++ column 1 13 12 ++ column 2 14 13

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem augment :
    oldEdges.length = 36 ∧ oldEdges.Nodup ∧ freeEdges.length = 9 ∧
    (oldEdges ++ freeEdges).Nodup ∧ incoming.length = 39 ∧ incoming.Nodup ∧
    incoming.all (fun x => oldEdges.contains x || freeEdges.contains x) = true := by
  decide

-- Two sink exchanges with the same helper z z' p.
-- x=0,a=1,b=2,d=3,c=4,p=5,z=6,z'=7.
def sharedOld := tri 6 1 2 ++ tri 7 3 4 ++ tri 6 7 5
def sharedFree := [edge 1 5,edge 3 5,edge 2 7,edge 4 6]
def sharedNew := tri 6 1 5 ++ tri 7 3 5 ++ tri 6 2 7

theorem shared :
    sharedOld.Nodup ∧ sharedNew.Nodup ∧ sharedNew.length = sharedOld.length ∧
    sharedNew.all (fun e => sharedOld.contains e || sharedFree.contains e) = true ∧
    edge 1 2 ∉ sharedNew ∧ edge 3 4 ∉ sharedNew := by decide

#print axioms next
#print axioms complete
#print axioms consistent
#print axioms spare
#print axioms augment
#print axioms shared
end Rows
