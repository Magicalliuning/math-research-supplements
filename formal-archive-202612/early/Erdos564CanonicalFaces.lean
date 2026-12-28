import Mathlib.Tactic

namespace Erdos564CanonicalFaces

/-- Highest differing coordinates at the seven branch points of an eight-leaf tree. -/
structure Ranks where
  root : Nat
  left : Nat
  right : Nat
  ll : Nat
  lr : Nat
  rl : Nat
  rr : Nat
  ll_lt : ll < left
  lr_lt : lr < left
  rl_lt : rl < right
  rr_lt : rr < right
  left_lt : left < root
  right_lt : right < root

/-- Evaluated on two different ordered leaves numbered from zero to seven. -/
def gap (r : Ranks) (x y : Nat) : Nat :=
  if x / 4 ≠ y / 4 then r.root
  else if x / 2 ≠ y / 2 then (if x < 4 then r.left else r.right)
  else if x < 2 then r.ll else if x < 4 then r.lr else if x < 6 then r.rl else r.rr

def face (r : Ranks) (up down : Bool) (x y z : Nat) : Bool :=
  if gap r x y < gap r y z then up else down

def quartet (r : Ranks) (base peak : Bool) (x y z w : Nat) : Bool :=
  let a := gap r x y
  let b := gap r y z
  let c := gap r z w
  if a < b then (if b < c then base else peak)
  else if b < c then !peak else base

def matched (r : Ranks) (up down base peak : Bool) (x y z w : Nat) : Prop :=
  let q := quartet r base peak x y z w
  let h := face r up down
  h x y z = q ∨ h x y w = q ∨ h x z w = q ∨ h y z w = q

theorem four_quartets_incompatible (r : Ranks) (up down base peak : Bool) :
    ¬(matched r up down base peak 0 1 2 4 ∧
      matched r up down base peak 0 4 6 7 ∧
      matched r up down base peak 0 1 4 5 ∧
      matched r up down base peak 0 2 3 4) := by
  have llRoot := r.ll_lt.trans r.left_lt
  have lrRoot := r.lr_lt.trans r.left_lt
  have rlRoot := r.rl_lt.trans r.right_lt
  have rrRoot := r.rr_lt.trans r.right_lt
  cases up <;> cases down <;> cases base <;> cases peak <;>
    norm_num [matched, face, quartet, gap, r.ll_lt, r.lr_lt, r.left_lt,
      llRoot, lrRoot, not_lt_of_gt r.rr_lt, not_lt_of_gt r.right_lt,
      not_lt_of_gt rrRoot, not_lt_of_gt rlRoot, not_lt_of_gt r.lr_lt]

end Erdos564CanonicalFaces
