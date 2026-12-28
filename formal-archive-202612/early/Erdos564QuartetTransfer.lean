import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! Two obstructions to transferring a four-uniform construction through
quartet parity. `quartet h` takes its arguments in their given order. All
applications below are on increasing subsequences and need no symmetry axiom. -/
namespace Erdos564QuartetTransfer

def quartet {V : Type*} (h : V → V → V → ZMod 2) (a b c d : V) : ZMod 2 :=
  h b c d + h a c d + h a b d + h a b c

private theorem double_zero (x : ZMod 2) : x+x=0 := by
  rw [← two_mul]; change (0 : ZMod 2)*x=0; rw [zero_mul]

/-- If four anchored quartets vanish then the opposite quartet vanishes. -/
theorem anchor_zero {V : Type*} (h : V → V → V → ZMod 2) (o a b c d : V)
    (abc : quartet h o a b c = 0) (abd : quartet h o a b d = 0)
    (acd : quartet h o a c d = 0) (bcd : quartet h o b c d = 0) :
    quartet h a b c d = 0 := by
  have total : quartet h o a b c + quartet h o a b d + quartet h o a c d +
      quartet h o b c d + quartet h a b c d = 0 := by
    unfold quartet
    calc
      _ = (h o a b + h o a b) +
          (h o a c + h o a c) +
          (h o a d + h o a d) +
          (h o b c + h o b c) +
          (h o b d + h o b d) +
          (h o c d + h o c d) +
          (h a b c + h a b c) +
          (h a b d + h a b d) +
          (h a c d + h a c d) +
          (h b c d + h b c d) := by ac_rfl
      _ = 0 := by simp [double_zero]
  simpa [abc,abd,acd,bcd] using total

/-- Each quartet takes two points from each of the two triples of vertices
{0,1,5} and {2,3,4}. Each triangle in its boundary occurs exactly twice. -/
theorem nine_quartets_impossible (h : Fin 6 → Fin 6 → Fin 6 → ZMod 2)
    (q0123 : quartet h 0 1 2 3 = 1) (q0124 : quartet h 0 1 2 4 = 1)
    (q0134 : quartet h 0 1 3 4 = 1) (q0235 : quartet h 0 2 3 5 = 1)
    (q0245 : quartet h 0 2 4 5 = 1) (q0345 : quartet h 0 3 4 5 = 1)
    (q1235 : quartet h 1 2 3 5 = 1) (q1245 : quartet h 1 2 4 5 = 1)
    (q1345 : quartet h 1 3 4 5 = 1) : False := by
  have total : quartet h 0 1 2 3 +
      quartet h 0 1 2 4 +
      quartet h 0 1 3 4 +
      quartet h 0 2 3 5 +
      quartet h 0 2 4 5 +
      quartet h 0 3 4 5 +
      quartet h 1 2 3 5 +
      quartet h 1 2 4 5 +
      quartet h 1 3 4 5 = 0 := by
    unfold quartet
    calc
      _ = (h 0 1 2 + h 0 1 2) +
          (h 0 1 3 + h 0 1 3) +
          (h 0 1 4 + h 0 1 4) +
          (h 0 2 3 + h 0 2 3) +
          (h 0 2 4 + h 0 2 4) +
          (h 0 2 5 + h 0 2 5) +
          (h 0 3 4 + h 0 3 4) +
          (h 0 3 5 + h 0 3 5) +
          (h 0 4 5 + h 0 4 5) +
          (h 1 2 3 + h 1 2 3) +
          (h 1 2 4 + h 1 2 4) +
          (h 1 2 5 + h 1 2 5) +
          (h 1 3 4 + h 1 3 4) +
          (h 1 3 5 + h 1 3 5) +
          (h 1 4 5 + h 1 4 5) +
          (h 2 3 5 + h 2 3 5) +
          (h 2 4 5 + h 2 4 5) +
          (h 3 4 5 + h 3 4 5) := by ac_rfl
      _ = 0 := by simp [double_zero]
  rw [q0123,q0124,q0134,q0235,q0245,q0345,q1235,q1245,q1345] at total
  exact (by decide : ¬ ((1 : ZMod 2)+1+1+1+1+1+1+1+1 = 0)) total

/-- The two published edge rules agree on the following witness. `old=true`
uses the extra test of Du et al. in the left valley. -/
def levelColour (a b : Nat) : Bool :=
  let i := min a b
  let j := max a b
  (i == 0 && (j == 2 || j == 3)) || (i == 1 && (j == 2 || j == 3)) ||
  (i == 2 && (j == 3 || j == 4))

def highBit (a b : Nat) : Nat := (a ^^^ b).log2

def rule (old : Bool) (i j k : Nat) (x y z : Bool) : Bool :=
  ((i < j && j < k || i > j && j > k) && x == y && y != z) ||
    (i > j && j < k && i > k && x != y && (!old || x == z)) ||
    (i > j && j < k && i < k && x == y && y == z)

def publishedEdge (old : Bool) (a b c d : Nat) : Bool :=
  let i := highBit a b
  let j := highBit b c
  let k := highBit c d
  rule old i j k (levelColour i j) (levelColour j k) (levelColour i k)

/-- In the right child of the anchor, the first gap w exceeds both internal
levels. Equal anchor pair colours suffice if the internal gaps descend. When
those gaps increase, the clique of zero coordinates gives y=c as well. -/
theorem cone_unmarked (old c y : Bool) {w a b : Nat} (ha : a < w) (hb : b < w)
    (consistent : a < b → y = c) : rule old w a b c y c = false := by
  by_cases hab : a < b
  · rw [consistent hab]
    cases c <;> cases old <;> simp [rule,ha.not_gt,hb.not_gt,hb,ha,hab,hab.not_gt]
  · cases c <;> cases y <;> cases old <;> simp [rule,ha.not_gt,hb.not_gt,hb,ha,hab]

/-- A monochromatic clique of the anchor link extends by the anchor on any
set where the anchored quartet parity vanishes. -/
theorem triangle_of_anchor {V : Type*} (h : V → V → V → ZMod 2) (o x y z : V)
    (c : ZMod 2) (p : quartet h o x y z = 0) (xy : h o x y = c)
    (xz : h o x z = c) (yz : h o y z = c) : h x y z = c := by
  unfold quartet at p
  rw [xy,xz,yz] at p
  have p' : h x y z + c = 0 := by
    calc
      _ = (h x y z + c) + (c+c) := by rw [double_zero,add_zero]
      _ = 0 := (by ac_rfl : _ = h x y z + c + c + c).trans p
  exact add_right_cancel (p'.trans (double_zero c).symm)

def nine : List (Nat × Nat × Nat × Nat) :=
  [(0,16,20,22),(0,16,20,23),(0,16,22,23),(0,20,22,31),(0,20,23,31),
   (0,22,23,31),(16,20,22,31),(16,20,23,31),(16,22,23,31)]

theorem both_rules_mark_nine (old : Bool) :
    nine.all (fun t => publishedEdge old t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  cases old <;> decide

end Erdos564QuartetTransfer
