import ColumnCounts

/-!
# A five-vertex graph inequality

The twenty input bits are two vertex sets and one simple graph.
Every bit assignment is represented by a column position. The
closed tests below are proved by the Lean kernel.
-/
namespace VCShadow.FiveGraph
open Finset Column
abbrev V := Fin 5
abbrev Edge := Finset V

def vertices : List V := [0,1,2,3,4]
def pairs : List Edge :=
  [{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}]
def triples : List Edge :=
  [{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},
   {1,2,3},{1,2,4},{1,3,4},{2,3,4}]

def a (v : V) := variableCol 20 v.val
def b (v : V) := variableCol 20 (5 + v.val)
def edge (e : Edge) := variableCol 20 (10 + pairs.idxOf e)
def triangle (t : Edge) := allCols 20 ((pairs.filter fun e => decide (e ⊆ t)).map edge)

def va := vertices.map a
def vb := vertices.map b
def ve := pairs.map edge
def vt := triples.map triangle
def vi := vertices.map fun v => a v &&& b v

def inc (S : Edge) (f : V → ℕ) := allCols 20 ((vertices.filter fun x => decide (x ∈ S)).map f)
def induced (f : V → ℕ) := pairs.map (fun e => edge e &&& inc e f)
def inside (f : V → ℕ) := triples.map (fun t => triangle t &&& inc t f)
def deg (x : V) := (pairs.filter fun e => decide (x ∈ e)).map edge

def degreeTest (x : V) :=
  threshold 20 (deg x) 1 &&& neg 20 (threshold 20 (a x :: b x :: deg x) 5)

def admissible := threshold 20 ve 5 &&& allCols 20 (vertices.map degreeTest)
def freeSide := threshold 20 va 4 &&& below 20 (ones 20 :: va) (induced a)
def jointSide (f : V → ℕ) :=
  threshold 20 (vertices.map f) 3 &&&
  below 20 (ones 20 :: ones 20 :: vertices.map f) (induced f ++ vi)
def forestTest (f : V → ℕ) :=
  below 20 (ones 20 :: induced f) (vertices.map f) &&& neg 20 (anyCol (inside f))

def freeConclusion := neg 20 (threshold 20 ve 8) &&&
  neg 20 (threshold 20 vt 3) &&& neg 20 (threshold 20 vb 4)
def jointConclusion := neg 20 (threshold 20 ve 7) &&&
  below 20 (induced a) va &&& below 20 (induced b) vb &&&
  below 20 vt [forestTest a,forestTest b]

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem free_check : (admissible &&& freeSide &&& neg 20 freeConclusion) = 0 := by
  decide +kernel

theorem joint_check :
    (admissible &&& jointSide a &&& jointSide b &&& neg 20 jointConclusion) = 0 := by
  decide +kernel

end VCShadow.FiveGraph
#print axioms VCShadow.FiveGraph.free_check
#print axioms VCShadow.FiveGraph.joint_check
