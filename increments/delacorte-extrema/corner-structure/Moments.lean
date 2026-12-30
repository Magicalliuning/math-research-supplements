import Completion
namespace Completion
open DelacorteSparse PrimeExchange Finset
variable {n : ℕ}

structure Row where
  mass : ℤ
  first : ℤ
  second : ℤ
  square : ℤ
deriving DecidableEq

def coefficients (x : Board n) (i : Rest n) : Row :=
  let w := fun j : Core n => W i.val j.val - 1
  let r := fun j : Core n => ((x j.val).1.val : ℤ)
  let c := fun j : Core n => ((x j.val).2.val : ℤ)
  ⟨∑ j, w j,∑ j, w j * r j,∑ j, w j * c j,∑ j, w j * (r j ^ 2 + c j ^ 2)⟩

def evaluate (a : Row) (s : Cells n) : ℤ :=
  let r : ℤ := s.1.val
  let c : ℤ := s.2.val
  a.mass * (r^2+c^2) - 2 * a.first * r - 2 * a.second * c + a.square

theorem edge_eq (x : Board n) (i j : Rest n) :
    edge x i j = evaluate (coefficients x i) (x j.val) := by
  change (∑ k : Core n, (W i.val k.val - 1) * D (x j.val) (x k.val)) = _
  simp only [coefficients,evaluate,D,sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
end Completion
#print axioms Completion.edge_eq
