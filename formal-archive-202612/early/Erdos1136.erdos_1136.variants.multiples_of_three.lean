import FormalConjectures.ErdosProblems.«1136»

/-! A shorter proof of the multiples-of-three case, following the merged proof by @Genbox. -/

open Set

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.multiples_of_three := by
  constructor
  · intro a ha b hb k h
    grind [dvd_add ha hb, Nat.prime_three.dvd_of_dvd_pow]
  have h (n : ℕ) : (3 * ·) '' Iio ⌈(n : ℝ) / 3⌉₊ = {m : ℕ | 3 ∣ m} ∩ Iio n := by
    ext
    simp [Nat.lt_ceil, lt_div_iff₀, dvd_def]
    norm_cast
    grind
  simpa [HasDensity, partialDensity, ← h, ncard_image_of_injective _
    (mul_right_injective₀ (Nat.succ_ne_zero 2)), div_eq_inv_mul, Function.comp_def] using
    (tendsto_nat_ceil_mul_div_atTop (a := (1 / 3 : ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop
