import Mathlib.Tactic
namespace Erdos564Opposite

/-- The exponent paid to force members into one fibre, with at least
two independently sampled outsiders. -/
theorem one_group (v j : ℕ) (h : 4 ≤ v) (hj : 2 ≤ j) :
    (v-j-1 < v-3) ∨ (j = 2 ∧ v-j-1 = v-3) := by omega

/-- Exhaust all union sizes of two distinct triples under paired sampling.
The last disjunct is precisely the two-complete-pairs exception. -/
theorem all_types (v a j : ℕ) (h1 : 4 ≤ v) (h2 : v ≤ 6)
    (h3 : 2*a+j ≤ v) :
    a < v-3 ∨
    (a = v-3 ∧ j ≤ 1) ∨
    (v = 4 ∧ a = 1 ∧ j = 2) ∨
    (v = 4 ∧ a = 2 ∧ j = 0) := by omega

theorem exceptional (x y b : Bool) (h : x = !b) (g : y = !b) :
    ¬ (x ≠ y) := by rw [h, g]; simp

theorem drop_outsiders (n m a b t : ℕ)
    (hn : 2*t ≤ n) (hm : m ≤ t) (ha : a ≤ m) (hb : b ≤ a) :
    t ≤ n-b := by omega

theorem single_count (n : ℕ) :
    n.choose 3 + n.choose 2 = (n+1).choose 3 := by
  rw [Nat.choose_succ_succ, Nat.add_comm]

theorem multiple_count (n l : ℕ) :
    n.choose 3 + l * n.choose 2 ≤ (n+l).choose 3 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Nat.choose_le_choose 2 (by omega : n ≤ n+l)
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.add_mul, one_mul]
    change _ ≤ (n+l).choose 2 + (n+l).choose 3
    omega

#print axioms one_group
#print axioms all_types
#print axioms exceptional
#print axioms drop_outsiders
#print axioms single_count
#print axioms multiple_count
end Erdos564Opposite
