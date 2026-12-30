import TwistSum

namespace OMA.S_half_connected_spanning_subgraphs.Twist
open Finset

/-- Start with the weak label b, follow all subsequent weak labels, then
close at u. The closing matching is straight if u=b and crossed if u=!b. -/
def boundary (b u : Bool) : List Bool → List Bool
  | [] => [b ^^ u]
  | c :: w => (b ^^ c) :: boundary c u w

def labelSum (n : ℕ) (b u : Bool) (f : List Bool → ℤ) : ℤ :=
  ∑ x : Fin n → Bool, f (boundary b u (List.ofFn x))

lemma label_succ (n : ℕ) (b u : Bool) (f : List Bool → ℤ) :
    labelSum (n+1) b u f =
      labelSum n b u (fun w => f (false :: w)) +
      labelSum n (!b) u (fun w => f (true :: w)) := by
  unfold labelSum
  rw [split_bits]
  cases b <;> simp [boundary,add_comm]

/-- Changing variables from vertex labels to letters, with fixed starting
label. This works for arbitrary word weights, including delta masses. -/
theorem label_difference (n : ℕ) (b : Bool) (f : List Bool → ℤ) :
    labelSum n b b f - labelSum n b (!b) f = signed (n+1) f := by
  induction n generalizing b f with
  | zero =>
    rw [signed_succ]
    cases b <;> simp [labelSum,boundary]
  | succ n ih =>
    rw [signed_succ,label_succ,label_succ,← ih b,← ih (!b), Bool.not_not]
    ring

def ringCount (h : ℕ) (crossed : Bool) : ℤ :=
  ∑ b, labelSum (h-1) b (b ^^ crossed) count

theorem ring_gain (h : ℕ) (hh : 0 < h) :
    ringCount h true - ringCount h false = 2 * (2^(h+1)-1) := by
  have step (b : Bool) :
      labelSum (h-1) b (b ^^ true) count - labelSum (h-1) b (b ^^ false) count =
      2^(h+1)-1 := by
    have hb := label_difference (h-1) b count
    rw [Nat.sub_add_cancel hh] at hb
    simp only [Bool.xor_true,Bool.xor_false]
    linarith [odd_excess h hh]
  unfold ringCount
  rw [← Finset.sum_sub_distrib,Fintype.sum_bool,step,step,two_mul]

#print axioms label_difference
#print axioms ring_gain
end OMA.S_half_connected_spanning_subgraphs.Twist
