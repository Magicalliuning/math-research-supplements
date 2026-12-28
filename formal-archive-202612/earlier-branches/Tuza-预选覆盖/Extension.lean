import Mathlib.Tactic

namespace PriorCover
open Finset

theorem missed_supported (p b s w cost D : ℕ)
    (base : p≤b) (pay : b+s≤cost) (spoke : w+s=2*p)
    (low : D*cost+p ≤ D*(3*p)) : p≤D*w := by
  nlinarith [Nat.mul_le_mul_left D base,Nat.mul_le_mul_left D pay,
    congrArg (fun a => D*a) spoke]

theorem missed_any (p s w cost D : ℕ)
    (pay : s≤cost) (spoke : w+s=2*p)
    (low : D*cost+p ≤ D*(2*p)) : p≤D*w := by
  nlinarith [Nat.mul_le_mul_left D pay,congrArg (fun a => D*a) spoke]

theorem crowded_lines (m L d D w : ℕ) (pos : 0<m) (large : 8*D≤m)
    (many : m^2*L≤D*w) (ub : w≤4*m*L+2*m^2*d) : L≤4*D*d := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<m^2 by positivity)
  have h := Nat.mul_le_mul_right (m*L) large
  have g := Nat.mul_le_mul_left D ub
  linarith

theorem triangle_density (N L d q D : ℕ) (size : 2≤N)
    (lines : q*(q-1)*L=N*(N-1)) (many : L≤4*D*d) :
    N^2≤8*q*(q-1)*D*d := by
  have h : N≤2*(N-1) := by omega
  have hn := Nat.mul_le_mul_left N h
  have hd := Nat.mul_le_mul_left (q*(q-1)) many
  linarith

theorem one_line {I : Type*} (Z : Finset I) (n : I → ℕ) (m : ℕ)
    (size : Z.card=2*m) (crowded : 4*m < ∑ i ∈ Z, n i) :
    ∃ i ∈ Z, 3 ≤ n i := by
  by_contra! low
  have b : (∑ i ∈ Z, n i) ≤ ∑ _i ∈ Z, 2 :=
    sum_le_sum (fun i hi => Nat.le_of_lt_succ (low i hi))
  simp [size] at b
  omega

theorem box_delete (allT mono rainbow N : ℕ)
    (part : allT=mono+rainbow) (bound : mono≤N^2)
    (enough : 2*N^2≤allT) : allT≤2*rainbow := by omega

theorem split_three (n best : ℕ)
    (avg : 6*n ≤ 27*best) : 2*n≤9*best := by omega

theorem greedy {T : Type*} [DecidableEq T]
    (pool chosen : Finset T) (kills : T → Finset T) (n : ℕ)
    (maximal : pool ⊆ chosen.biUnion kills)
    (localBound : ∀ t ∈ chosen, (kills t).card ≤ 9*n) :
    pool.card ≤ 9*n*chosen.card := by
  calc
    _ ≤ (chosen.biUnion kills).card := card_le_card maximal
    _ ≤ ∑ t ∈ chosen, (kills t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ chosen, 9*n := sum_le_sum localBound
    _ = 9*n*chosen.card := by simp [Nat.mul_comm]

theorem linear_supply (n allT rainbow best r : ℕ)
    (h : allT ≤ 2*rainbow) (s : 2*rainbow≤9*best) (g : best≤9*n*r) :
    allT ≤ 81*n*r := by linarith

theorem crossed_line (n other old pages : ℕ)
    (rest : other+2≤n) (incident : old=0) (shared : pages≤1) :
    other+old+pages+1≤n := by omega

theorem local_cover (n onOwner nonOwner : ℕ)
    (meet : n≤onOwner) (newEdge : 1≤nonOwner) :
    n+1 ≤ onOwner+nonOwner := by omega

theorem global_cover (p r paid add oldFee : ℕ)
    (newEdges : paid+add=3*r)
    (lines : p+add≤oldFee) :
    p+3*r≤oldFee+paid := by omega

theorem exceeds (p r : ℕ) (pos : 0<r) :
    2*(p+r)<2*p+3*r ∧ (p+3*r≤2*(p+r) ↔ r≤p) := by omega

theorem old_cost (p m L s t : ℕ) (skipped : s+2*m*L=2*p)
    (tips : t=m*L) : s+t+m*L=2*p ∧ s+p+2*m*L=3*p := by constructor <;> linarith

section EdgeFamily
variable {I E : Type*} [DecidableEq E]

theorem residual_lower [Nonempty E] (J : Finset I)
    (Q : I → Finset E) (C X : Finset E)
    (uncovered : ∀ i ∈ J, Disjoint (Q i) C)
    (disjoint : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Q i) (Q j))
    (cover : ∀ i ∈ J, ∃ e ∈ Q i, e ∈ C ∪ X) :
    J.card ≤ (X \ C).card := by
  classical
  have h : ∀ i ∈ J, ∃ e, e ∈ Q i ∧ e ∈ X \ C := by
    intro i hi
    obtain ⟨e,hq,u⟩ := cover i hi
    have out : e ∉ C := fun hc => disjoint_left.mp (uncovered i hi) hq hc
    exact ⟨e,hq,mem_sdiff.mpr ⟨(mem_union.mp u).resolve_left out,out⟩⟩
  choose! f hf using h
  refine card_le_card_of_injOn f (fun i hi => (hf i hi).2) ?_
  intro i hi j hj eq
  by_contra ne
  apply disjoint_left.mp (disjoint i hi j hj ne) (hf i hi).1
  rw [eq]
  exact (hf j hj).1
end EdgeFamily

#print axioms missed_supported
#print axioms missed_any
#print axioms crowded_lines
#print axioms triangle_density
#print axioms one_line
#print axioms box_delete
#print axioms split_three
#print axioms greedy
#print axioms linear_supply
#print axioms crossed_line
#print axioms local_cover
#print axioms global_cover
#print axioms exceeds
#print axioms old_cost
#print axioms residual_lower

end PriorCover
