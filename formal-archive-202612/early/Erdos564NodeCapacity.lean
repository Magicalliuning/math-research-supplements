import Mathlib.Tactic

namespace Erdos564NodeCapacity

/-- A binary decomposition of a graph with uniformly coloured cross edges.
At `true` nodes cross edges are red. Empty subtrees may be retained. -/
inductive Tree
  | leaf (used : Bool)
  | join (red : Bool) (left right : Tree)

def size : Tree → Nat
  | .leaf b => if b then 1 else 0
  | .join _ l r => size l + size r

def clique (color : Bool) : Tree → Nat
  | .leaf b => if b then 1 else 0
  | .join c l r => if c = color then clique color l + clique color r
      else max (clique color l) (clique color r)

theorem product_bound (t : Tree) : size t ≤ clique true t * clique false t := by
  induction t with
  | leaf b => cases b <;> simp [size,clique]
  | join c l r il ir =>
    cases c
    · simp only [clique, Bool.false_eq_true, ↓reduceIte, size, Nat.mul_add]
      exact Nat.add_le_add (il.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
        (ir.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
    · simp only [clique, Bool.true_eq_false, ↓reduceIte, size, Nat.add_mul]
      exact Nat.add_le_add (il.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
        (ir.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

/-- The two coordinates count remaining halvings of the red capacity and
remaining single decrements of the blue capacity. -/
def exponent : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | i+1, j+1 => 1 + exponent i (j+1) + exponent (i+1) j

theorem exponent_binomial (i j : Nat) :
    exponent i j + 1 = 2 * (i+j).choose i := by
  induction i generalizing j with
  | zero => simp [exponent]
  | succ i outer =>
    induction j with
    | zero => simp [exponent]
    | succ j inner =>
      have first := outer (j+1)
      have second := inner
      rw [show i+1+(j+1) = (i+j+1)+1 by omega, Nat.choose_succ_succ]
      rw [show i+(j+1) = i+j+1 by omega] at first
      rw [show i+1+j = i+j+1 by omega] at second
      simp only [Nat.succ_eq_add_one] at first second ⊢
      rw [exponent]
      omega

#print axioms product_bound
#print axioms exponent_binomial
end Erdos564NodeCapacity
