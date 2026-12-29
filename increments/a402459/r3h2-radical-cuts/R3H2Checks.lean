import R3H2Bounds

namespace R3H2Bounds

-- Sanity check for block_comp on n = 4, X = 17, 3^4 - 1 - 17 = 62.
example : RadicalCut.block (3 ^ 4 - 1 - 17) 1 2 + RadicalCut.block 17 1 2 + 1 = 3 ^ 2 :=
  block_comp (n := 4) (X := 17) (s := 1) (r := 2) (by decide) (by decide)

-- Verify Witness implies 3 ∤ u and the exact shifted-window identity 2x² + 1 = 2(3^n - u)² + 1 - (3^n)².
theorem to_sfa_eq {n u x : ℕ} (hw : Witness n u x) :
    2 * (3 ^ n - u) ^ 2 + 1 = 2 * x ^ 2 + (3 ^ n) ^ 2 := by
  have hu : u ≤ 3 ^ n := by have := hw.small_u; omega
  have he := hw.eq
  have hsub : ((3 ^ n - u : ℕ) : ℤ) = (3 ^ n : ℤ) - u := by
    rw [Nat.cast_sub hu, Nat.cast_pow, Nat.cast_ofNat]
  have heZ : 2 * (x : ℤ) ^ 2 + 4 * u * 3 ^ n = ((3 ^ n : ℤ)) ^ 2 + 2 * u ^ 2 + 1 := by
    exact_mod_cast he
  have hZ : 2 * ((3 ^ n - u : ℕ) : ℤ) ^ 2 + 1 = 2 * (x : ℤ) ^ 2 + ((3 ^ n : ℤ)) ^ 2 := by
    rw [hsub]; linarith
  exact_mod_cast hZ

end R3H2Bounds
