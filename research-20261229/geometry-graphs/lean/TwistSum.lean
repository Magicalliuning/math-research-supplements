import TwistRing
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Linarith

namespace OMA.S_half_connected_spanning_subgraphs.Twist
open Matrix Finset

def signed (n : ℕ) (f : List Bool → ℤ) : ℤ :=
  ∑ x : Fin n → Bool, (-1:ℤ)^((List.ofFn x).count true) * f (List.ofFn x)

lemma split_bits {α : Type} [AddCommMonoid α] (n : ℕ)
    (f : (Fin (n+1) → Bool) → α) :
    ∑ x, f x = (∑ x, f (Fin.cons false x)) + ∑ x, f (Fin.cons true x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

@[simp] lemma signed_zero (f : List Bool → ℤ) : signed 0 f = f [] := by
  simp [signed]

lemma signed_succ (n : ℕ) (f : List Bool → ℤ) :
    signed (n+1) f = signed n (fun w => f (false :: w)) -
                       signed n (fun w => f (true :: w)) := by
  unfold signed
  rw [split_bits]
  simp [pow_succ,sub_eq_add_neg]

theorem signed_wheel (n : ℕ) (A : M) :
    signed n (fun w => (A * wheel w).trace) = (A * (link-cut)^n).trace := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [signed_succ]
    simp only [wheel_false,wheel_true,← mul_assoc,ih]
    rw [pow_succ',← mul_assoc,mul_sub,sub_mul,Matrix.trace_sub]

lemma signed_gap (n t : ℕ) :
    signed n (fun w => if true ∈ w then 0 else 2^(t+w.length+1)) = 2^(t+n+1) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [signed_succ]
    have z : signed n (fun _ => 0) = 0 := by simp [signed]
    simp only [List.mem_cons, Bool.true_eq_false, false_or, List.length_cons,
      true_or,if_true, z,sub_zero]
    simpa [Nat.add_comm,Nat.add_left_comm] using ih (t+1)

/-- Signed difference over all words, with one fair two-bit choice per site. -/
theorem odd_excess (n : ℕ) (hn : 0 < n) :
    -signed n count = 2^(n+1)-1 := by
  let g : List Bool → ℤ := fun w => if true ∈ w then 0 else 2^(0+w.length+1)
  have eq : signed n (fun w => (1 * wheel w).trace) = signed n count + signed n g := by
    unfold signed g
    simp only [one_mul, count_trace, zero_add, mul_add, Finset.sum_add_distrib]
  have hp : (link-cut)^n = link-cut := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hk ▸ signed_power k
  have on : (link-cut).trace = 1 := by norm_num [Matrix.trace_fin_two,link,cut]
  rw [signed_wheel,hp,one_mul,on] at eq
  change 1 = signed n count + signed n (fun w => if true ∈ w then 0 else 2^(0+w.length+1)) at eq
  rw [signed_gap,zero_add] at eq
  linarith

#print axioms signed_wheel
#print axioms odd_excess
end OMA.S_half_connected_spanning_subgraphs.Twist
