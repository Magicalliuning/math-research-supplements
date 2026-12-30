import Through

/-! Common centers for the thirteen-label path and for a twelve-label
path with one leaf attached at an interior vertex. -/
namespace V13.LongAxis
open V13.Orbit
abbrev Node := Fin 13
abbrev Parent := Node → Node
abbrev Attach := Fin 5

/-- Reflection puts the branch at one of positions 1 to 5. -/
def forkAt (a : Attach) : Node := ⟨a.val+1,by omega⟩

def along (r i : Node) : Node :=
  if h : i.val < r.val then ⟨i.val+1,by omega⟩ else ⟨i.val-1,by omega⟩

def twig (a : Attach) (r i : Node) : Node :=
  if i=r then r else if i=12 then forkAt a else
  if r=12 then (if i=forkAt a then 12 else along (forkAt a) i) else along r i

def levels (a : Attach) (r i : Node) : ℕ :=
  let ab := forkAt a
  let R := if r=12 then ab else r
  let I := if i=12 then ab else i
  if i=r then 0 else
    I.val-R.val+(R.val-I.val)+(if i=12 then 1 else 0)+(if r=12 then 1 else 0)

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem ranked : ∀ (a : Attach) (r i : Node), i ≠ r →
    levels a r (twig a r i)+1 = levels a r i := by decide +kernel

theorem twigRooted (a : Attach) (r : Node) : rooted r (twig a r) :=
  ⟨levels a r,fun i n => by have := ranked a r i n; omega⟩

def hits (p : Parent) (M : List Node) : ℕ → Node → Bool
  | 0, i => decide (i ∈ M)
  | j+1,i => decide (i ∈ M) || hits p M j (p i)

def markSets (r : Node) (long : Bool) : List (ℕ × List Node) :=
  [(3,[r,3,6,if long then 9 else 8]),(4,[r,4,if long then 8 else 7]),(6,[r,6])]

theorem pathMarks :
    ∀ (k : Fin 7) (i : Node), (markSets (pathRoot k) true).all
      (fun s => hits (toward k) s.2 s.1 i) = true := by decide +kernel

theorem forkMarks :
    ∀ (a : Attach) (r i : Node), (markSets r false).all
      (fun s => hits (twig a r) s.2 s.1 i) = true := by decide +kernel

theorem hitsIndex {p : Parent} {M : List Node} {i : Node} {k : ℕ} (h : hits p M k i = true) :
    ∃ m ≤ k, p^[m] i ∈ M := by
  induction k generalizing i with
  | zero => exact ⟨0,le_rfl,by simpa [hits] using h⟩
  | succ k ih =>
    rw [hits,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨0,Nat.zero_le _,h⟩
    obtain ⟨m,le,e⟩ := ih h
    exact ⟨m+1,by omega,by rw [Function.iterate_succ_apply];exact e⟩

end V13.LongAxis
#print axioms V13.LongAxis.twigRooted
#print axioms V13.LongAxis.pathMarks
#print axioms V13.LongAxis.forkMarks
#print axioms V13.LongAxis.hitsIndex
