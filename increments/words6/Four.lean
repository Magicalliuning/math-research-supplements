import Finite
import Eight

namespace Words6

private def col4 (a b c d : ℕ) : Col
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def left4 (v : L6) : Col :=
  match v.val with
  | 0 => col4 6 24 37 53
  | 1 => col4 8 23 38 55
  | 2 => col4 9 18 39 52
  | 3 => col4 14 21 40 49
  | 4 => col4 10 25 32 51
  | _ => col4 11 28 35 50

def right4 (v : R8) : Col :=
  match v.val with
  | 0 => col4 7 15 29 44
  | 1 => col4 16 30 47 54
  | 2 => col4 0 22 31 41
  | 3 => col4 1 19 33 42
  | 4 => col4 2 20 26 45
  | 5 => col4 3 12 34 46
  | 6 => col4 4 13 27 48
  | _ => col4 5 17 36 43

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
theorem four : Rep edge 4 := by
  refine ⟨56,left4,right4,?_⟩
  unfold Word Independent Runs Apart Alternates Starts
  decide +kernel

#print axioms four
end Words6
