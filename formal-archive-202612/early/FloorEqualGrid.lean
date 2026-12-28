import FloorGrid

open OMA.S_mo_487180

namespace FloorSumResearch

private theorem equal_grid_shift (ns : List ℕ) (t : ℝ) (j : ℤ) :
    floorSum ns (t + j) = floorSum ns t + (ns.sum : ℤ) * j := by
  induction ns with
  | nil => simp [floorSum]
  | cons n ns ih =>
    have coef : (n : ℝ) * (t + j) = n * t + ((n : ℤ) * j : ℤ) := by push_cast; ring
    change ⌊(n : ℝ) * (t + j)⌋ + floorSum ns (t + j) =
      ⌊(n : ℝ) * t⌋ + floorSum ns t + (((n :: ns).sum : ℕ) : ℤ) * j
    rw [coef, Int.floor_add_intCast, ih, List.sum_cons, Nat.cast_add]
    ring

private theorem equal_grid_zero (ns : List ℕ) : floorSum ns 0 = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change ⌊(n : ℝ) * 0⌋ + floorSum ns 0 = 0
    simp [ih]

/-- When all sums of slopes agree, the same winner occurs on the first unit grid.
For any family with a competitor the endpoint k=D can be excluded. -/
theorem equal_slope_grid_minimum (S : Finset (ℝ → ℤ)) (D A : ℕ) (hD : 0 < D)
    (hrep : ∀ g ∈ S, ∃ ns : List ℕ, (∀ n ∈ ns, n ∣ D) ∧ ns.sum = A ∧ g = floorSum ns)
    (x : ℝ) (f : ℝ → ℤ) (hf : f ∈ S) (hmin : ∀ g ∈ S, g ≠ f → f x < g x) :
    ∃ k : ℕ, 0 < k ∧ k ≤ D ∧ ((∃ g ∈ S, g ≠ f) → k < D) ∧
      ∀ g ∈ S, g ≠ f → f ((k : ℝ) / D) < g ((k : ℝ) / D) := by
  classical
  let r := Int.fract x
  let k := ⌊(D : ℝ) * r⌋₊
  have hr : 0 ≤ r := Int.fract_nonneg _
  have hr' : r < 1 := Int.fract_lt_one _
  have hlt : k < D := (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg D) hr)).mpr
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hr' (show (0 : ℝ) < D by exact_mod_cast hD))
  have values (g : ℝ → ℤ) (hg : g ∈ S) :
      g x = g ((k : ℝ) / D) + (A : ℤ) * ⌊x⌋ := by
    obtain ⟨ns, hdiv, hA, rfl⟩ := hrep g hg
    rw [floorSum_grid ns D hD hdiv r hr, ← hA]
    simpa only [r, Int.fract_add_floor] using equal_grid_shift ns (Int.fract x) ⌊x⌋
  have strict (g : ℝ → ℤ) (hg : g ∈ S) (hne : g ≠ f) : f ((k : ℝ)/D) < g ((k : ℝ)/D) := by
    have h := hmin g hg hne
    rw [values f hf, values g hg] at h
    exact (add_lt_add_iff_right _).mp h
  by_cases hk : k = 0
  · have zero (g : ℝ → ℤ) (hg : g ∈ S) : g ((k : ℝ)/D) = 0 := by
      obtain ⟨ns, _, _, rfl⟩ := hrep g hg
      rw [hk]
      simp only [Nat.cast_zero, zero_div]
      exact equal_grid_zero ns
    have none (g : ℝ → ℤ) (hg : g ∈ S) (hne : g ≠ f) : False := by
      have bad := strict g hg hne
      rw [zero g hg, zero f hf] at bad
      exact lt_irrefl _ bad
    refine ⟨1, by decide, hD, ?_, ?_⟩
    · rintro ⟨g,hg,hne⟩
      exact (none g hg hne).elim
    · exact fun g hg hne => (none g hg hne).elim
  · exact ⟨k, Nat.pos_of_ne_zero hk, hlt.le, fun _ => hlt, strict⟩

/-- On the denominator-12 grid, the equal-slope pair [1,4] and [2,3] shows that
searching only the lower half of the first period can miss the prescribed winner. -/
theorem twelve_grid_upper_half :
    gridValue [1,4] 8 12 < gridValue [2,3] 8 12 ∧
      ∀ k : Fin 7, gridValue [2,3] k 12 ≤ gridValue [1,4] k 12 := by decide

#print axioms equal_slope_grid_minimum
#print axioms twelve_grid_upper_half

end FloorSumResearch
