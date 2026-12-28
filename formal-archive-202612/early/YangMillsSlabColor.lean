import Mathlib

namespace YangMillsSlabColor
noncomputable section

/-- Color a cycle of arbitrary length, including odd periodic tori. -/
def color (l k : ℕ) : ℕ := if k+1 = l then 2 else k%2

theorem next_color {l k : ℕ} (hl : 2 ≤ l) (hk : k < l) :
    color l k ≠ color l ((k+1)%l) := by
  by_cases last : k+1 = l
  · simp [color,last,Nat.mod_self,show 1 ≠ l by omega]
  · rw [Nat.mod_eq_of_lt (by omega : k+1<l)]
    unfold color
    split <;> split <;> omega

/-- Same-time pivots at adjacent spatial vertices cannot both be used
when each vertex owns one time residue class. -/
theorem separated_slots {k n a b : ℕ} (conflict : a ≠ b) :
    ¬ (k%n=a ∧ k%n=b) := fun h => conflict (h.1.symm.trans h.2)

theorem pivots_per_block {n : ℕ} (hn : 0 < n) (r : Fin n) (m : ℕ) :
    (Finset.range (n*m)).filter (fun t => t%n=r.val) =
      (Finset.range m).image (fun j => n*j+r.val) := by
  ext t
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨ht,eqn⟩
    refine ⟨t/n,(Nat.div_lt_iff_lt_mul hn).mpr (by simpa [Nat.mul_comm] using ht),?_⟩
    rw [← eqn,Nat.add_comm,Nat.mod_add_div]
  · rintro ⟨j,hj,rfl⟩
    constructor
    · calc
        n*j+r.val < n*j+n := Nat.add_lt_add_left r.isLt _
        _ = n*(j+1) := by ring
        _ ≤ n*m := Nat.mul_le_mul_left _ hj
    · simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]
end
end YangMillsSlabColor
