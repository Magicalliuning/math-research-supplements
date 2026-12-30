import StarFormula
import Mathlib.Algebra.BigOperators.Fin

/-! A three-state spin sum and a local identity for eliminating adjacent
vertices. The three labels are the nonzero vectors of the binary plane. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open Finset
abbrev V := Fin 2 × Fin 2
def bit (i : Fin 3) : V :=
  if i=0 then (1,0) else if i=1 then (0,1) else (1,1)

def sign (x y : V) : ℤ := if x.1*y.2=x.2*y.1 then 1 else -1

lemma sign_mul : ∀ a b c : V, sign (a+b) c=sign a c*sign b c := by decide +kernel
lemma sign_swap : ∀ a b : V, sign a b=sign b a := by decide +kernel
lemma sign_zero : ∀ a : V, sign 0 a=1 := by decide +kernel
lemma sign_const : ∀ a b : V, sign a b*sign a b=1 := by decide +kernel
lemma sign_label : ∀ i j, sign (bit i) (bit j) = if i=j then 1 else -1 := by decide +kernel

def one (a : V) : ℤ := ∑ x : Fin 3, sign (bit x) a
def two (a b : V) : ℤ :=
  ∑ y : Fin 3, ∑ x : Fin 3, sign (bit y) b * sign (bit x) (bit y+a)

set_option maxRecDepth 5000 in
theorem local_elimination : ∀ a b : V, two a b + one b + sign a b*one a = 3*sign a b := by
  decide +kernel

set_option maxRecDepth 5000 in
theorem local_pivot : ∀ a b : V,
    two a b - sign a b*two a b = -3*(1-sign a b) := by decide +kernel

variable {n : ℕ}
def color (c : Fin n → Fin 3) (A : Finset (Fin n)) : V := ∑ i∈A, bit (c i)

theorem character (c : Fin n → Fin 3) (A : Finset (Fin n)) (b : V) :
    (∏ i∈A, sign (bit (c i)) b) = sign (color c A) b := by
  unfold color
  induction A using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,sign_zero]
  | @insert i A hi ih => rw [prod_insert hi,sum_insert hi,ih,sign_mul]

#print axioms sign_mul
#print axioms local_elimination
#print axioms local_pivot
#print axioms character
end OMA.S_half_connected_spanning_subgraphs.Phase
