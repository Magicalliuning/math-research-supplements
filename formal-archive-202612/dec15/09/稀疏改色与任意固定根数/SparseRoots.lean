import Mathlib.Tactic
namespace Erdos564SparseRoots
open Finset

/-- The alteration step samples with rate t, where A*t^2=1/2. -/
theorem alteration (m A t : ℝ) (eq : 2*A*t^2 = 1) :
    m*t - A*m*t^3 = m*t/2 := by
  linear_combination -(m*t/2) * eq

theorem expectation (p b c : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hb : 0 ≤ b) (hc : c = b * (p/2)^j) (hp : 0 ≤ p) :
    3*c/2 ≤ 3*b/4*p^j := by
  have ge : (2 : ℝ) ≤ 2^j := by simpa using
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
  have hs : 0 ≤ b * (p/2)^j := by positivity
  have eq : p^j = (p/2)^j * 2^j := by rw [← mul_pow]; norm_num
  rw [hc, eq]
  nlinarith [mul_le_mul_of_nonneg_left ge hs]

/-- Triples indexed by (root, exceptional vertex, witness) use disjoint
coordinates. A witness must be outside the whole exceptional set. -/
theorem fresh {V : Type*} [DecidableEq V] (X Z : Finset V) (dis : Disjoint X Z)
    {x z w x' z' w' : V} (hx : x ∈ X) (hz : z ∈ Z)
    (hw : w ∉ X ∪ Z) (hx' : x' ∈ X) (hz' : z' ∈ Z)
    (hw' : w' ∉ X ∪ Z)
    (eq : ({x,z,w} : Finset V) = {x',z',w'}) :
    x = x' ∧ z = z' ∧ w = w' := by
  have xx : x ∈ ({x',z',w'} : Finset V) := by rw [← eq]; simp
  have zz : z ∈ ({x',z',w'} : Finset V) := by rw [← eq]; simp
  have ww : w ∈ ({x',z',w'} : Finset V) := by rw [← eq]; simp
  simp only [mem_insert, mem_singleton] at xx zz ww
  have dx : x ≠ z' := fun e => disjoint_left.mp dis hx (e.symm ▸ hz')
  have dz : z ≠ x' := fun e => disjoint_left.mp dis (e.symm ▸ hx') hz
  have ax : x ≠ w' := fun e => hw' (mem_union_left _ (e ▸ hx))
  have az : z ≠ w' := fun e => hw' (mem_union_right _ (e ▸ hz))
  have wx : w ≠ x' := fun e => hw (mem_union_left _ (e.symm ▸ hx'))
  have wz : w ≠ z' := fun e => hw (mem_union_right _ (e.symm ▸ hz'))
  tauto

/-- Passing all new sets of size at most h guarantees every child state. -/
theorem children {V : Type*} [DecidableEq V] (pass : Finset V → Prop)
    (X : Finset V) (w : V) (h : ℕ)
    (old : ∀ Y ⊆ X, pass Y)
    (new : ∀ Y ⊆ X, Y.card < h → pass (insert w Y)) :
    ∀ T ⊆ insert w X, T.card ≤ h → pass T := by
  intro T sub small
  by_cases hw : w ∈ T
  · have ss : T.erase w ⊆ X := by
      intro x hx
      obtain ⟨ne, mem⟩ := mem_erase.mp hx
      exact (mem_insert.mp (sub mem)).resolve_left ne
    have lt := card_erase_lt_of_mem hw
    simpa only [insert_erase hw] using new _ ss (lt.trans_le small)
  · apply old
    intro x hx
    exact (mem_insert.mp (sub hx)).resolve_left (fun e => hw (e ▸ hx))

/-- Choosing a new split within one period uses one depth allowance. -/
theorem interval (a b l r j R m : ℕ) (lo : 1+(j+1)*R ≤ l)
    (hi : r+(j+1)*R ≤ m) (lr : l < r)
    (aa : a+R ≥ l) (al : a < l) (rb : r < b) (bb : b ≤ r+R) :
    1+j*R ≤ a ∧ a < l ∧ l < r ∧ r < b ∧ b+j*R ≤ m := by
  rw [Nat.add_mul, one_mul] at lo hi
  omega

/-- Three words with two equal entries never form a rainbow, even after
projection to any subset of coordinates. -/
theorem projection {P Q : Type*} (f : P → Q) (r s t : P)
    (h : s = t ∨ s = r ∨ t = r) :
    f s = f t ∨ f s = f r ∨ f t = f r := by
  rcases h with e|e|e <;> simp [e]

#print axioms alteration
#print axioms expectation
#print axioms fresh
#print axioms children
#print axioms interval
#print axioms projection
end Erdos564SparseRoots
