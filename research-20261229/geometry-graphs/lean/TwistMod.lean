import TwistAnchors
import Mathlib.Tactic.Linarith

/-! A parity obstruction for a wheel, allowing any positive-sized bundle
of parallel spokes at each vertex. -/
namespace OMA.S_half_connected_spanning_subgraphs.Twist
open Matrix

def pair (a b : ℤ) : M := !![8*a*b-a-2*b,4*a*b-a-b;2*b,b]

lemma pair_eq (a b : ℤ) :
    layer (2*a) * layer (2*b) = (2:ℤ) • pair a b := by
  rw [layer_matrix,layer_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair] <;> ring

lemma trace_three (a b c : ℤ) :
    (layer (2*a) * layer (2*b) * layer (2*c)).trace =
      4*(16*a*b*c-2*a*b-2*a*c-2*b*c) := by
  rw [pair_eq,smul_mul_assoc,Matrix.trace_smul,layer_matrix]
  simp [Matrix.trace_fin_two,pair]
  ring

theorem wheel_mod_four (xs : List ℤ) (hl : 3 ≤ xs.length) (he : ∀ x ∈ xs, 2 ∣ x) :
    ∃ k : ℤ, circle 1 xs = 4*k + 2 := by
  rw [circle_eq,spool_one,one_mul]
  match xs with
  | [] | [_] | [_,_] => simp at hl
  | [x,y,z] =>
    simp only [List.forall_mem_cons] at he
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,_⟩ := he
    refine ⟨16*a*b*c-2*a*b-2*a*c-2*b*c-1,?_⟩
    rw [layers_cons,layers_cons,layers_cons,layers_nil,mul_one,← mul_assoc,trace_three]
    ring
  | x::y::z::w::tail =>
    simp only [List.forall_mem_cons] at he
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩,_⟩ := he
    refine ⟨(pair a b * pair c d * layers tail).trace - 1,?_⟩
    rw [layers_cons,layers_cons,layers_cons,layers_cons,← mul_assoc,← mul_assoc (layer (2*c)),
      pair_eq,pair_eq,← mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
      smul_mul_assoc,Matrix.trace_smul,Matrix.trace_smul]
    simp only [smul_eq_mul]
    ring

theorem wheel_exclusion (xs : List ℤ) (hl : 3 ≤ xs.length) (he : ∀ x ∈ xs, 2 ∣ x) :
    2 * circle 1 xs ≠ 2^xs.length * xs.prod := by
  obtain ⟨k,hk⟩ := wheel_mod_four xs hl he
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hl
  rw [hk,ht,pow_add,mul_assoc]
  omega

#print axioms wheel_mod_four
#print axioms wheel_exclusion
end OMA.S_half_connected_spanning_subgraphs.Twist
