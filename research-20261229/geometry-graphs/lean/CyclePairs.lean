import CycleCharacters
import Mathlib.Tactic.IntervalCases

namespace OMA.S_half_connected_spanning_subgraphs.CycleSwitch
open Finset

variable {α : Type*} [DecidableEq α]

def edge (a b : α) : ℤ := if a = b then 1 else 2

def matching (a b c d : α) (w : Bool) : ℤ :=
  if w then edge a d * edge b c else edge a c * edge b d

def minor (a b c d : α) : ℤ :=
  matching a b c d false - matching a b c d true

lemma minor_eq (a b c d : α) :
    minor a b c d = edge a c * edge b d - edge a d * edge b c := by
  simp [minor,matching]

@[simp] lemma same_left (a c d : α) : minor a a c d = 0 := by
  rw [minor_eq,mul_comm,sub_self]

@[simp] lemma same_right (a b c : α) : minor a b c c = 0 := by
  rw [minor_eq,sub_self]

lemma overlap (a b c d : α) (h : minor a b c d ≠ 0) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra! hn
  exact h (by simp [minor_eq,edge,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2])

lemma size_bound (a b c d : α) : |minor a b c d| ≤ 3 := by
  rw [minor_eq]
  unfold edge
  split_ifs <;> norm_num

lemma change_bound (a b c d : α) (h : ¬ (a = c ∧ b = d) ∧ ¬ (a = d ∧ b = c)) :
    |minor a b c d| ≤ 2 := by
  rw [minor_eq]
  unfold edge
  split_ifs <;> norm_num <;> tauto

theorem binary (a c : Bool) : minor a (!a) c (!c) = -3 * (sgn a * sgn c) := by
  cases a <;> cases c <;> decide

theorem cyclic {ι : Type*} [Fintype ι] (τ : Equiv.Perm ι) (x : ι → Bool) :
    (∏ i, minor (x i) (!(x i)) (x (τ i)) (!(x (τ i)))) =
         (-3)^Fintype.card ι := by
  simp only [binary,Finset.prod_mul_distrib,prod_const,card_univ]
  rw [Equiv.prod_comp τ (fun i => sgn (x i)), ← prod_mul_distrib]
  simp

/-- Thus any partition sum over two-colour labels satisfying the paired
constraints has its entire sign given by the parity of the cycle length.
The positive quantity W can include fixed missing edges and exterior counts. -/
theorem leading {ι β : Type*} [Fintype ι] (τ : Equiv.Perm ι) (s : Finset β)
    (x : β → ι → Bool) (W : β → ℤ) :
    (∑ p ∈ s, (-W p) * (∏ i, minor (x p i) (!(x p i))
         (x p (τ i)) (!(x p (τ i))))) = -(-3)^Fintype.card ι * ∑ p ∈ s, W p := by
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [cyclic τ (x p)]
  ring

theorem erase_pair {ι : Type*} [Fintype ι] (a b c d : ι → α) (i : ι) (h : a i = b i) :
    (∏ j, minor (a j) (b j) (c j) (d j)) = 0 :=
  prod_eq_zero (mem_univ i) (by rw [h,same_left])

#print axioms size_bound
#print axioms change_bound
#print axioms cyclic
#print axioms leading
#print axioms erase_pair
end OMA.S_half_connected_spanning_subgraphs.CycleSwitch
