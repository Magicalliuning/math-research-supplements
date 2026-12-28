import Mathlib.Tactic
namespace Erdos564Partners
open Finset

/-- Distinct directed sockets keep distinct endpoints after the pivot is erased. -/
theorem partner_inj {I V : Type*} (p : I → V) (h : Function.Injective p)
    (σ : Equiv.Perm V) : Function.Injective (fun i => σ (p i)) :=
  σ.injective.comp h

theorem survives {V : Type*} [DecidableEq V] (A : Finset V)
    (σ : Equiv.Perm V) (der : ∀ x, σ x ≠ x)
    (x : V) (h : σ x ∈ A) : σ x ∈ A.erase x :=
  mem_erase.mpr ⟨der x, h⟩

/-- The size of an actual two-row join. -/
theorem joined {V : Type*} [DecidableEq V] (A B : Finset V) (x y : V)
    (dis : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (a b : ℕ) (ha : A.card = 2+a) (hb : B.card = 2+b) :
    (A.erase x ∪ B.erase y).card = 2+(a+b) := by
  have hd : Disjoint (A.erase x) (B.erase y) :=
    dis.mono (erase_subset _ _) (erase_subset _ _)
  rw [card_union_of_disjoint hd, card_erase_of_mem hx, card_erase_of_mem hy]
  omega

theorem trunc (u v z L : ℕ) (hu : u ≤ L) (hv : v ≤ L)
    (h : 2+u+v ≤ z) : u+v ≤ min (2*L) (z-2) := by omega

/-- Fully verify the loss in weighted sums for the selected directed pairs. -/
theorem retained {ι : Type*} [Fintype ι] (S : Finset ι) (f : ι → ℕ)
    (L n D : ℕ) (bound : ∀ i, f i ≤ L)
    (loss : Fintype.card ι ≤ S.card + n + 2*D) :
    ∑ i, f i ≤ ∑ i ∈ S, f i + (n+2*D)*L := by
  classical
  have h := Finset.sum_le_sum (s := univ \ S) (fun i _ => bound i)
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ S), card_univ] at h
  have hx : (Fintype.card ι - S.card)*L ≤ (n+2*D)*L :=
    Nat.mul_le_mul_right _ (by omega)
  rw [← sum_sdiff (subset_univ S)]
  omega

/-- Counting both orientations of the matched pairs. -/
theorem twice {ι : Type*} [Fintype ι] (flip : Equiv.Perm ι)
    (w cost : ι → ℕ) (bound : ∀ i, w i + w (flip i) ≤ cost i) :
    2*(∑ i, w i) ≤ ∑ i, cost i := by
  have h := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_add_distrib, Equiv.sum_comp flip w, ← two_mul] at h
  exact h

theorem both (P Q A B n L d e : ℕ)
    (h₀ : 2*P ≤ A + 2*((n+2*d)*L)) (h₁ : 2*Q ≤ B + 2*((n+2*e)*L)) :
    2*(P+Q) ≤ A+B + 2*L*(2*n + 2*(d+e)) := by nlinarith

theorem tail (q d W err : ℝ) (dpos : 0 < d)
    (h : 1 - 2*err ≤ W) (b : 2 + d*W/2 ≤ q) :
    1/2 - (q-2)/d ≤ err := by
  have a : W/2 ≤ (q-2)/d := by
    apply (le_div_iff₀ dpos).mpr
    nlinarith
  linarith

theorem separate_rows (t a b i j : ℕ) (h : i+j ≤ a+b) :
    t*(t-a-b)^2 ≤ t*(t-a)*(t-i-j) := by
  rw [sq, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

theorem random_cost (t D L : ℕ) (h : 6*(L+2) ≤ D^2) :
    6*(t*L + 2*t) ≤ t*D^2 := by
  convert Nat.mul_le_mul_left t h using 1
  ring

#print axioms partner_inj
#print axioms survives
#print axioms joined
#print axioms trunc
#print axioms retained
#print axioms twice
#print axioms both
#print axioms tail
#print axioms separate_rows
#print axioms random_cost
end Erdos564Partners
