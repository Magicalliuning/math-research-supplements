import OMAStatements.S_mo_487180

open OMA.S_mo_487180

namespace FloorSumResearch

/-- Away from the breakpoints, reflection complements every floor to its slope minus one. -/
theorem floorSum_reflection (ns : List ℕ) (t : ℝ)
    (ht : ∀ n ∈ ns, ∀ z : ℤ, (n : ℝ) * t ≠ (z : ℝ)) :
    floorSum ns t + floorSum ns (1 - t) = (ns.sum : ℤ) - ns.length := by
  induction ns with
  | nil => simp [floorSum]
  | cons n ns ih =>
    have hlt : (⌊(n : ℝ) * t⌋ : ℝ) < (n : ℝ) * t :=
      lt_of_le_of_ne (Int.floor_le _) (ht n (by simp) _).symm
    have hnext := Int.lt_floor_add_one ((n : ℝ) * t)
    have href : ⌊(n : ℝ) * (1 - t)⌋ = (n : ℤ) - ⌊(n : ℝ) * t⌋ - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> nlinarith
    have htail := ih (fun j hj => ht j (List.mem_cons_of_mem _ hj))
    have cons_value (x : ℝ) : floorSum (n :: ns) x = ⌊(n : ℝ) * x⌋ + floorSum ns x := rfl
    rw [cons_value, cons_value, href, List.sum_cons, List.length_cons]
    simp only [Nat.cast_add, Nat.cast_succ]
    omega

#print axioms floorSum_reflection

end FloorSumResearch
