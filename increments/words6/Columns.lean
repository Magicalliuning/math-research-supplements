import Masks
import Mathlib.GroupTheory.Perm.Basic

namespace Words6

abbrev Table := Mask → ℕ
def Sound (a : Table) := ∀ j : ℕ, Real (fun m => (a m).testBit j = true)

def stack (n : ℕ) (a b : Table) : Table :=
  fun m => a m % 2^n ||| (b m <<< n)

theorem Sound.stack {a b : Table} (ha : Sound a) (hb : Sound b) (n : ℕ) :
    Sound (Words6.stack n a b) := by
  intro j
  by_cases e : j < n
  · apply (ha j).sub
    intro m h
    simpa [Words6.stack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
      e,show ¬ j ≥ n by omega] using h
  · apply (hb (j-n)).sub
    intro m h
    simpa [Words6.stack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
      e,show j ≥ n by omega] using h

theorem Sound.relabel {a : Table} (ha : Sound a) (p : Label) :
    Sound (fun m => a (rename p m)) :=
  fun j => (ha j).relabel p (fun _ h => h)

theorem empty_table (h : Real (fun _ => False)) : Sound (fun _ => 0) := by
  intro j
  exact h.sub (fun _ e => by simp at e)

def singleCol (w : Template) : Table :=
  fun m => if w.right.any (fun r => r.m == m) then 1 else 0

theorem single_sound {w : Template} (h : Real (supp w)) : Sound (singleCol w) := by
  intro j
  apply h.sub
  intro m hm
  unfold singleCol at hm
  split at hm
  · rename_i he
    simpa only [supp,List.any_eq_true,beq_iff_eq] using he
  · simp at hm

def base : List Template → Table
  | [] => fun _ => 0
  | w::ws => stack 1 (singleCol w) (base ws)

theorem base_sound (e : Real (fun _ => False)) {ws : List Template}
    (h : ∀ w ∈ ws, Real (supp w)) : Sound (base ws) := by
  induction ws with
  | nil => exact empty_table e
  | cons w ws ih =>
    exact (single_sound (h w (by simp))).stack (ih fun x hx => h x (by simp [hx])) 1

def extend (n : ℕ) (a : Table) : List Label → Table
  | [] => a
  | p::ps => stack n (fun m => a (rename p m)) (extend n a ps)

theorem Sound.extend {a : Table} (h : Sound a) (n : ℕ) (ps : List Label) :
    Sound (Words6.extend n a ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact (h.relabel p).stack ih n

def stage (a : Table) : Table :=
  let b := extend 26 a [Equiv.swap 1 0]
  let c := extend 52 b [Equiv.swap 2 0, Equiv.swap 2 1]
  let d := extend 156 c [Equiv.swap 3 0, Equiv.swap 3 1, Equiv.swap 3 2]
  let e := extend 624 d [Equiv.swap 4 0, Equiv.swap 4 1, Equiv.swap 4 2, Equiv.swap 4 3]
  extend 3120 e [Equiv.swap 5 0, Equiv.swap 5 1, Equiv.swap 5 2, Equiv.swap 5 3, Equiv.swap 5 4]

theorem Sound.stage {a : Table} (h : Sound a) : Sound (Words6.stage a) := by
  unfold Words6.stage
  repeat apply Sound.extend
  exact h

#print axioms Sound.stage
end Words6
