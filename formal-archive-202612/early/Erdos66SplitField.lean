import Mathlib

namespace Erdos66SplitField

open Finset

/-- Integer addresses of two lifts of the same fine plane point. -/
def address (v t x y c j : ℤ) := j*(t*v^2) + x + v*c + t*v*y

theorem same_point_difference (v t x y c d i j : ℤ) :
    address v t x y c i - address v t x y d j = (i-j)*(t*v^2) + v*(c-d) := by
  unfold address
  ring

theorem different_prime_displacements {p f d : ℕ} (h : p.Coprime f)
    (hd : 0 < d) (hsize : d < p*f) (hf : f ∣ d) : ¬p ∣ d := by
  intro hp
  exact (not_le.mpr hsize) (Nat.le_of_dvd hd (h.mul_dvd_of_dvd_of_dvd hp hf))

/-- Each exceptional cell accounts for at most M excess hits beyond its first. -/
theorem count_occupied {ι : Type*} [DecidableEq ι] (cells : Finset ι)
    (X : ι → ℕ) (M b : ℕ) (hM : ∀ i ∈ cells, X i ≤ M)
    (hb : (cells.filter (fun i ↦ 2 ≤ X i)).card ≤ b) :
    ∑ i ∈ cells, X i ≤ (cells.filter (fun i ↦ 0 < X i)).card + b*M := by
  calc
    _ ≤ ∑ i ∈ cells, ((if 0 < X i then 1 else 0) + (if 2 ≤ X i then M else 0)) := by
      apply sum_le_sum
      intro i hi
      have := hM i hi
      split_ifs <;> omega
    _ = (cells.filter (fun i ↦ 0 < X i)).card +
        (cells.filter (fun i ↦ 2 ≤ X i)).card*M := by
      rw [sum_add_distrib]
      simp [← Finset.sum_filter]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right M hb) _

end Erdos66SplitField

#print axioms Erdos66SplitField.same_point_difference
#print axioms Erdos66SplitField.different_prime_displacements
#print axioms Erdos66SplitField.count_occupied
