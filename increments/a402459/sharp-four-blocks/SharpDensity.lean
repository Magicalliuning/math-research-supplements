import SharpFourBlocks
import Density

namespace SharpFour

open DenseSquare

/-- Exact integer core: the identity
`S^2 + 4ad + 4bc = 6ad + 2(a+2b)(d+2c) + (a+b-c-d)^2`
turns the three capped four-block estimates into the sharp constant
`1/2 + 1/√3 ≈ 1.077350`. -/
theorem core_opt {a b c d S M : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hS : S = a + b + c + d)
    (hl : M ≤ a * (a + 2 * b))
    (hr : M ≤ d * (d + 2 * c))
    (hm : 3 * M + 2 * a * d + 2 * b * c ≤ S ^ 2) :
    12 * M * S ^ 2 + 4 * M ^ 2 ≤ 3 * S ^ 4 := by
  have hprod : M ^ 2 ≤ a * d * (a + 2 * b) * (d + 2 * c) := by
    calc M ^ 2 = M * M := sq M
      _ ≤ (a * (a + 2 * b)) * (d * (d + 2 * c)) := mul_le_mul hl hr hM (by positivity)
      _ = a * d * (a + 2 * b) * (d + 2 * c) := by ring
  have hamgm : 4 * (6 * a * d) * (2 * (a + 2 * b) * (d + 2 * c)) ≤
      (6 * a * d + 2 * (a + 2 * b) * (d + 2 * c)) ^ 2 := by
    nlinarith only [sq_nonneg (6 * a * d - 2 * (a + 2 * b) * (d + 2 * c))]
  have hsum : 6 * a * d + 2 * (a + 2 * b) * (d + 2 * c) ≤ S ^ 2 + 4 * a * d + 4 * b * c := by
    rw [hS]
    nlinarith only [sq_nonneg (a + b - c - d)]
  have htop : S ^ 2 + 4 * a * d + 4 * b * c ≤ 3 * S ^ 2 - 6 * M := by
    linarith only [hm]
  have hchain : 0 ≤ 6 * a * d + 2 * (a + 2 * b) * (d + 2 * c) := by positivity
  have hsq : (6 * a * d + 2 * (a + 2 * b) * (d + 2 * c)) ^ 2 ≤ (3 * S ^ 2 - 6 * M) ^ 2 :=
    pow_le_pow_left₀ hchain (hsum.trans htop) 2
  have hf : 48 * M ^ 2 ≤ (3 * S ^ 2 - 6 * M) ^ 2 := by
    nlinarith only [hprod, hamgm, hsq]
  linarith only [hf]

/-- Discrete wrapper shifting `a ↦ 2a + 1`, `d ↦ 2d + 1`, `b ↦ 2b`, `c ↦ 2c`. -/
theorem optimize_sharp {a b c d t m : ℕ} (ht : t = a + b + c + d)
    (hl : m ≤ a * (a + 1) + 2 * a * b)
    (hr : m ≤ d * (d + 1) + 2 * d * c)
    (hm : 3 * m + 2 * a * d + 2 * b * c ≤ t * (t + 1)) :
    12 * m * (t + 1) ^ 2 + 4 * m ^ 2 ≤ 3 * ((t + 1) ^ 2) ^ 2 := by
  have h := core_opt
    (a := 2 * (a : ℤ) + 1) (b := 2 * (b : ℤ)) (c := 2 * (c : ℤ)) (d := 2 * (d : ℤ) + 1)
    (S := 2 * ((t : ℤ) + 1)) (M := 4 * (m : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by push_cast [ht]; ring)
    (by have : (m : ℤ) ≤ a * (a + 1) + 2 * a * b := by exact_mod_cast hl
        nlinarith)
    (by have : (m : ℤ) ≤ d * (d + 1) + 2 * d * c := by exact_mod_cast hr
        nlinarith)
    (by have : 3 * (m : ℤ) + 2 * a * d + 2 * b * c ≤ t * (t + 1) := by exact_mod_cast hm
        have hle : (a : ℤ) + d ≤ t := by exact_mod_cast (show a + d ≤ t by omega)
        nlinarith)
  have hZ : 12 * (m : ℤ) * ((t : ℤ) + 1) ^ 2 + 4 * (m : ℤ) ^ 2 ≤ 3 * (((t : ℤ) + 1) ^ 2) ^ 2 := by
    nlinarith only [h]
  exact_mod_cast hZ

/-- Binary-digit wrapper (`{0, 1}` digits only), doubling `m`. -/
theorem optimize_binary {a b c d t m : ℕ} (ht : t = a + b + c + d)
    (hl : 2 * m ≤ a * (a + 1) + 2 * a * b)
    (hr : 2 * m ≤ d * (d + 1) + 2 * d * c)
    (hm : 6 * m + 2 * a * d + 2 * b * c ≤ t * (t + 1)) :
    24 * m * (t + 1) ^ 2 + 16 * m ^ 2 ≤ 3 * ((t + 1) ^ 2) ^ 2 := by
  have h := optimize_sharp (m := 2 * m) ht hl hr (by omega)
  linarith only [h]

theorem rational_sharp {u m : ℕ} (h : 12 * m * u + 4 * m ^ 2 ≤ 3 * u ^ 2) :
    56 * m ≤ 13 * u := by
  by_contra! hh
  have hm : 0 < m := by omega
  have hlt : (13 * u : ℤ) < 56 * m := by exact_mod_cast hh
  have hZ : 12 * (m : ℤ) * u + 4 * (m : ℤ) ^ 2 ≤ 3 * (u : ℤ) ^ 2 := by exact_mod_cast h
  have hpos : (0 : ℤ) < 13 * u + 4 * m := by omega
  have hneg : 3 * ((13 * u : ℤ) - 56 * m) * (13 * u + 4 * m) < 0 := by
    nlinarith only [hlt, hpos]
  have hid : 169 * (3 * (u : ℤ) ^ 2 - 12 * m * u - 4 * m ^ 2) + 4 * m ^ 2 =
      3 * ((13 * u : ℤ) - 56 * m) * (13 * u + 4 * m) := by ring
  nlinarith only [hZ, hneg, hid, sq_nonneg (m : ℤ)]

theorem rational_binary {u m : ℕ} (h : 24 * m * u + 16 * m ^ 2 ≤ 3 * u ^ 2) :
    112 * m ≤ 13 * u := by
  have h' : 12 * (2 * m) * u + 4 * (2 * m) ^ 2 ≤ 3 * u ^ 2 := by linarith only [h]
  have := rational_sharp h'
  omega

/-- General sharp profile for any square (allowing zeros in the output). -/
theorem square_profile_sharp {H k y W m : ℕ} (hy : y < 3 ^ H) (hk : 4 * k ≤ H)
    (hW : W ≤ wt (2 * H) (y ^ 2)) (h : m = W + 2 * k - (2 * H + 2))
    (h3 : 0 < m → 3 * m + 2 * k + (H - 4 * k) + 2 ≤ W) :
    12 * m * (wt H y + 1) ^ 2 + 4 * m ^ 2 ≤ 3 * ((wt H y + 1) ^ 2) ^ 2 := by
  obtain ⟨a, b, c, d, ht, hl, hr, hm⟩ := budgets_both hy hk
  by_cases hz : m = 0
  · simp [hz]
  have h3' := h3 (by omega)
  apply optimize_sharp ht (by omega) (by omega) (by omega)

/-- Sharp binary-digit profile for any square whose root uses only `{0, 1}`. -/
theorem square_profile_binary {H k y W m : ℕ} (hy : y < 3 ^ H) (hk : 4 * k ≤ H)
    (h2 : wt2 H y = 0) (hW : W ≤ wt (2 * H) (y ^ 2)) (h : m = W + 2 * k - (2 * H + 2))
    (h3 : 0 < m → 3 * m + 2 * k + (H - 4 * k) + 2 ≤ W) :
    24 * m * (wt H y + 1) ^ 2 + 16 * m ^ 2 ≤ 3 * ((wt H y + 1) ^ 2) ^ 2 := by
  obtain ⟨a, b, c, d, ht, hl, hr, hm⟩ := budgets_binary hy hk h2
  by_cases hz : m = 0
  · simp [hz]
  have h3' := h3 (by omega)
  apply optimize_binary ht (by omega) (by omega) (by omega)

def demand' (L : ℕ) : ℕ := L + 2 * ((L + 1) / 2 / 4) - (2 * ((L + 1) / 2) + 2)

/-- Sharp integer form of `U ≥ (1/2 + 1/√3) L - O(1)` (`14/13 ≈ 1.076923`,
improving `18/17 ≈ 1.058824`). -/
theorem dense_sharp {L y : ℕ} (hy : y ^ 2 < 3 ^ L) (hw : wt L (y ^ 2) = L) :
    12 * demand' L * (support L y + 1) ^ 2 + 4 * demand' L ^ 2 ≤ 3 * ((support L y + 1) ^ 2) ^ 2 ∧
    14 * L ≤ 13 * (support L y + 1) ^ 2 + 238 := by
  let H := (L + 1) / 2
  let k := H / 4
  have hl : L ≤ 2 * H := by omega
  have hb : y < 3 ^ H := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    rw [← pow_mul, mul_comm H 2] at hs
    have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hl
    omega
  have hW : L ≤ wt (2 * H) (y ^ 2) := by have := wt_mono hl (y ^ 2); omega
  have h3 : 0 < demand' L → 3 * demand' L + 2 * k + (H - 4 * k) + 2 ≤ L := by
    intro hm; unfold demand' at hm ⊢; dsimp [H, k] at hm ⊢; omega
  have hm := square_profile_sharp (H := H) (k := k) (W := L) (m := demand' L)
    hb (by omega) hW rfl h3
  refine ⟨hm, ?_⟩
  have hv := rational_sharp hm
  have hd : L ≤ 4 * demand' L + 17 := by unfold demand'; omega
  change 14 * L ≤ 13 * (wt H y + 1) ^ 2 + 238
  omega

/-- If `y` uses only ternary digits `{0, 1}`, the leading constant more than doubles
to `1 + 2/√3 ≈ 2.154701` (`28/13 ≈ 2.153846`). -/
theorem dense_binary {L y : ℕ} (hy : y ^ 2 < 3 ^ L) (hw : wt L (y ^ 2) = L)
    (h2 : wt2 ((L + 1) / 2) y = 0) :
    24 * demand' L * (support L y + 1) ^ 2 + 16 * demand' L ^ 2 ≤ 3 * ((support L y + 1) ^ 2) ^ 2 ∧
    28 * L ≤ 13 * (support L y + 1) ^ 2 + 476 := by
  let H := (L + 1) / 2
  let k := H / 4
  have hl : L ≤ 2 * H := by omega
  have hb : y < 3 ^ H := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    rw [← pow_mul, mul_comm H 2] at hs
    have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hl
    omega
  have hW : L ≤ wt (2 * H) (y ^ 2) := by have := wt_mono hl (y ^ 2); omega
  have h3 : 0 < demand' L → 3 * demand' L + 2 * k + (H - 4 * k) + 2 ≤ L := by
    intro hm; unfold demand' at hm ⊢; dsimp [H, k] at hm ⊢; omega
  have hm := square_profile_binary (H := H) (k := k) (W := L) (m := demand' L)
    hb (by omega) h2 hW rfl h3
  refine ⟨hm, ?_⟩
  have hv := rational_binary hm
  have hd : L ≤ 4 * demand' L + 17 := by unfold demand'; omega
  change 28 * L ≤ 13 * (wt H y + 1) ^ 2 + 476
  omega

/-- Global digit-type inequality for any dense square:
`t₁` counts digit `1` and `t₂` counts digit `2` in `y`. -/
theorem dense_digit_type {L y : ℕ} (hy : y ^ 2 < 3 ^ L) (hw : wt L (y ^ 2) = L) :
    2 * L + wt1 ((L + 1) / 2) y ^ 2 ≤
      2 * support L y ^ 2 + wt1 ((L + 1) / 2) y + 2 * wt2 ((L + 1) / 2) y := by
  let H := (L + 1) / 2
  have hl : L ≤ 2 * H := by omega
  have hb : y < 3 ^ H := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    rw [← pow_mul, mul_comm H 2] at hs
    have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hl
    omega
  have h := wt_sq12 L H y hb
  rw [hw] at h
  exact h

end SharpFour
