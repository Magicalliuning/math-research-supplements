import Mathlib.Tactic
namespace Erdos564Cross
open Finset

/-- Two line permutations are counted via a single permutation of actual endpoints. -/
theorem reindex {V : Type*} [Fintype V] (σ τ : Equiv.Perm V)
    (w : V → V → ℕ) (r c loss : V → ℕ)
    (h : ∀ x, r x + c x ≤ w (σ x) (τ x) + loss x) :
    ∑ x, r x + ∑ x, c x ≤
    (∑ z, w z ((σ.symm.trans τ) z)) + ∑ x, loss x := by
  have q := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, sum_add_distrib] at q
  have s := Equiv.sum_comp σ (fun z => w z ((σ.symm.trans τ) z))
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at s
  rw [s] at q
  exact q

theorem different {V : Type*} (x u v : V) (R C : Set V)
    (a : u ∈ R) (b : v ∈ C) (inter : ∀ y ∈ R, y ∈ C → y = x)
    (move : u ≠ x) : u ≠ v := by
  intro e
  exact move (inter u a (e.symm ▸ b))

theorem disjoint_after {V : Type*} [DecidableEq V] (A B : Finset V)
    (x : V) (only : ∀ y ∈ A, y ∈ B → y = x) : Disjoint (A.erase x) (B.erase x) := by
  rw [disjoint_left]
  intro y ha hb
  have u := mem_erase.mp ha
  exact u.1 (only y u.2 (mem_erase.mp hb).2)

theorem fixed_cost (a b u L : ℕ) (A : a ≤ L) (B : b ≤ L)
    (stay : a = 0 ∨ b = 0) (hasA : a ≤ u) (hasB : b ≤ u) :
    a + b ≤ min (2*L) u := by omega

theorem bottom (s p : ℕ) (h : 3 ≤ s → s ≤ p) : s ≤ p+2 := by omega

theorem three_stars (a b c e t q d : ℕ)
    (sorted : a ≥ b ∧ b ≥ c ∧ c ≥ e)
    (cap : a ≤ q) (ex : t = 2*q+d) (large : 16 ≤ d)
    (mass : 2*t ≤ 2*(a+b+c+e)+d+8) :
    t ≤ 16*a ∧ d ≤ 8*b ∧ d ≤ 8*c ∧ 2 ≤ c := by omega

theorem count_stars (a b c t d m : ℕ) (atop : t ≤ 16*a)
    (bmid : d ≤ 8*b) (clow : d ≤ 8*c) (actual : a*b*c ≤ 2*m) :
    t*d^2 ≤ 2048*m := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul atop bmid) clow
  calc
    t*d^2 = t*d*d := by ring
    _ ≤ _ := h
    _ = 1024*(a*b*c) := by ring
    _ ≤ 1024*(2*m) := Nat.mul_le_mul_left _ actual
    _ = _ := by ring

/-- In a simple bipartite graph a used endpoint rules out at most one
edge in the other star with a centre on the same side. -/
theorem one_conflict {V : Type*} [DecidableEq V] (S : Finset V) (v : V)
    (h : 2 ≤ S.card) : S.card ≤ 2*(S.erase v).card := by
  by_cases hv : v ∈ S
  · rw [card_erase_of_mem hv]
    omega
  · rw [erase_eq_of_notMem hv]
    omega

#print axioms reindex
#print axioms different
#print axioms disjoint_after
#print axioms fixed_cost
#print axioms bottom
#print axioms three_stars
#print axioms count_stars
#print axioms one_conflict
end Erdos564Cross
