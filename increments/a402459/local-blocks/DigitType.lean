import FourBlocks

/-!
# Sharp four-block and digit-type support bounds for ternary squares

Liuning Peng (@Magicalliuning), 29 December 2026.
Strengthens the four-block support inequality by capping both middle
cross terms `2AD` and `2BC`, and refines the weight bounds by splitting
the counts of ternary digits `1` and `2`. Pure Mathlib, Lean 4.33.1.
-/
namespace SharpFour

open DenseSquare

/-- Number of ternary digits equal to `1` below position `n`. -/
def wt1 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 3 = 1 then 1 else 0) + wt1 n (x / 3)

/-- Number of ternary digits equal to `2` below position `n`. -/
def wt2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 3 = 2 then 1 else 0) + wt2 n (x / 3)

@[simp] theorem wt1_zero (n : ℕ) : wt1 n 0 = 0 := by
  induction n <;> simp_all [wt1]

@[simp] theorem wt2_zero (n : ℕ) : wt2 n 0 = 0 := by
  induction n <;> simp_all [wt2]

theorem wt_eq_add (n x : ℕ) : wt n x = wt1 n x + wt2 n x := by
  induction n generalizing x with
  | zero => simp [wt, wt1, wt2]
  | succ n ih =>
    rw [wt, wt1, wt2, ih]
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [h] <;> omega

theorem wt1_split (k n x : ℕ) : wt1 (k + n) x = wt1 k x + wt1 n (x / 3 ^ k) := by
  induction k generalizing x with
  | zero => simp [wt1]
  | succ k ih =>
    rw [Nat.succ_add, wt1, wt1, ih, Nat.div_div_eq_div_mul, ← pow_succ', add_assoc]

theorem wt2_split (k n x : ℕ) : wt2 (k + n) x = wt2 k x + wt2 n (x / 3 ^ k) := by
  induction k generalizing x with
  | zero => simp [wt2]
  | succ k ih =>
    rw [Nat.succ_add, wt2, wt2, ih, Nat.div_div_eq_div_mul, ← pow_succ', add_assoc]

theorem cat12 {x y k l : ℕ} (hx : x < 3 ^ k) :
    wt1 (k + l) (x + 3 ^ k * y) = wt1 k x + wt1 l y ∧
    wt2 (k + l) (x + 3 ^ k * y) = wt2 k x + wt2 l y := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, wt1, wt2]
  | succ k ih =>
    rw [pow_succ] at hx
    have hdiv : (x + 3 ^ (k + 1) * y) / 3 = x / 3 + 3 ^ k * y := by
      rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    have hmod : (x + 3 ^ (k + 1) * y) % 3 = x % 3 := by
      rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
    obtain ⟨h1, h2⟩ := ih (by omega : x / 3 < 3 ^ k)
    constructor
    · rw [Nat.succ_add, wt1, wt1, hdiv, hmod, h1, add_assoc]
    · rw [Nat.succ_add, wt2, wt2, hdiv, hmod, h2, add_assoc]

theorem cut12 {z k l : ℕ} (hz : z < 3 ^ (k + l)) :
    ∃ x y, x < 3 ^ k ∧ y < 3 ^ l ∧ z = x + 3 ^ k * y ∧
      wt (k + l) z = wt k x + wt l y ∧
      wt1 (k + l) z = wt1 k x + wt1 l y ∧
      wt2 (k + l) z = wt2 k x + wt2 l y := by
  obtain ⟨x, y, hx, hy, he, hw⟩ := cut hz
  obtain ⟨h1, h2⟩ := cat12 (l := l) (y := y) hx
  rw [← he] at h1 h2
  exact ⟨x, y, hx, hy, he, hw, h1, h2⟩

theorem wt_two (n k z : ℕ) (hz : z < 3 ^ k) :
    wt n (2 * z) ≤ wt1 k z + 2 * wt2 k z := by
  induction k generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hz
    have hm := ih (z / 3) (by omega)
    have he : 2 * z = 2 * (z % 3) + 3 * (2 * (z / 3)) := by
      symm
      linear_combination 2 * (Nat.mod_add_div z 3)
    rw [he, wt1, wt2]
    have ht := wt_add n (2 * (z % 3)) (3 * (2 * (z / 3)))
    have hs : wt n (3 * (2 * (z / 3))) ≤ wt n (2 * (z / 3)) := by
      simpa [pow_one] using wt_move 1 n (2 * (z / 3))
    have hd : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases hd with h | h | h
    · have : wt n (2 * (z % 3)) = 0 := by simp [h]
      simp only [h, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add, mul_zero] at ht ⊢
      omega
    · have hc := wt_cap (k := 1) (x := 2 * (z % 3)) (by omega) n
      simp only [h, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add] at ht hc ⊢
      omega
    · have hc := wt_cap (k := 2) (x := 2 * (z % 3)) (by omega) n
      simp only [h, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at ht hc ⊢
      omega

theorem wt_cross12 (n k l x y : ℕ) (hx : x < 3 ^ k) (hy : y < 3 ^ l) :
    wt n (2 * x * y) + wt1 k x * wt1 l y ≤ 2 * wt k x * wt l y := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hm := ih (x / 3) (by omega)
    have he : 2 * x * y = 2 * (x % 3) * y + 3 * (2 * (x / 3) * y) := by
      symm
      linear_combination 2 * y * (Nat.mod_add_div x 3)
    rw [he, wt, wt1]
    have ht := wt_add n (2 * (x % 3) * y) (3 * (2 * (x / 3) * y))
    have hs : wt n (3 * (2 * (x / 3) * y)) ≤ wt n (2 * (x / 3) * y) := by
      simpa [pow_one] using wt_move 1 n (2 * (x / 3) * y)
    have hd : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hd with h | h | h
    · have : wt n (2 * (x % 3) * y) = 0 := by simp [h]
      simp only [h, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at ht this ⊢
      omega
    · have h2 := wt_two n l y hy
      have hwe := wt_eq_add l y
      simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at ht ⊢
      have hm1 : 2 * 1 * y = 2 * y := by ring
      rw [hm1] at ht
      nlinarith only [ht, hs, hm, h2, hwe]
    · have hu := wt_smallmul (u := 2 * (x % 3)) (by omega) n l y hy
      simp only [h, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at ht hu ⊢
      nlinarith only [ht, hs, hm, hu]

theorem shifted_cross12 {n k l x y : ℕ} (hx : x < 3 ^ k) (hy : y < 3 ^ l) (j : ℕ) :
    wt n (3 ^ j * (2 * x * y)) + wt1 k x * wt1 l y ≤ 2 * wt k x * wt l y := by
  have hm := wt_move j n (2 * x * y)
  have hc := wt_cross12 n k l x y hx hy
  omega

theorem wt_sq12 (n k x : ℕ) (hx : x < 3 ^ k) :
    2 * wt n (x ^ 2) + wt1 k x ^ 2 ≤ 2 * wt k x ^ 2 + wt1 k x + 2 * wt2 k x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hz : x / 3 < 3 ^ k := by omega
    have hm := ih (x / 3) hz
    have hwe := wt_eq_add k (x / 3)
    let d := x % 3
    let z := x / 3
    have he : x ^ 2 = d ^ 2 + (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2) := by
      calc
        _ = (d + 3 * z) ^ 2 := by rw [show d + 3 * z = x from Nat.mod_add_div x 3]
        _ = _ := by ring
    have h1 := wt_add n (d ^ 2) (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2)
    have h2 := wt_add n (3 ^ 1 * (2 * d * z)) (3 ^ 2 * z ^ 2)
    have h3 := wt_move 1 n (2 * d * z)
    have h4 := wt_move 2 n (z ^ 2)
    have hstep : wt n (x ^ 2) ≤ wt n (d ^ 2) + wt n (2 * d * z) + wt n (z ^ 2) := by
      rw [he]; omega
    rw [wt, wt1, wt2]
    change 2 * wt n (x ^ 2) + ((if d = 1 then 1 else 0) + wt1 k z) ^ 2 ≤
      2 * ((if d = 0 then 0 else 1) + wt k z) ^ 2 +
      ((if d = 1 then 1 else 0) + wt1 k z) +
      2 * ((if d = 2 then 1 else 0) + wt2 k z)
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by unfold d; omega
    rcases hd with h | h | h
    · have hv : wt n (d ^ 2) = 0 := by simp [h]
      have hu : wt n (2 * d * z) = 0 := by simp [h]
      simp only [h, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, zero_add]
      change 2 * wt n (z ^ 2) + wt1 k z ^ 2 ≤ 2 * wt k z ^ 2 + wt1 k z + 2 * wt2 k z at hm
      omega
    · have hv := wt_cap (k := 1) (x := d ^ 2) (by rw [h]; decide) n
      have hu : wt n (2 * d * z) ≤ wt1 k z + 2 * wt2 k z := by
        rw [h, mul_one]; exact wt_two n k z hz
      simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide, zero_add]
      change 2 * wt n (z ^ 2) + wt1 k z ^ 2 ≤ 2 * wt k z ^ 2 + wt1 k z + 2 * wt2 k z at hm
      nlinarith only [hstep, hv, hu, hm, hwe]
    · have hv := wt_cap (k := 2) (x := d ^ 2) (by rw [h]; decide) n
      have hu := wt_smallmul (u := 2 * d) (by omega) n k z hz
      simp only [h, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add]
      change 2 * wt n (z ^ 2) + wt1 k z ^ 2 ≤ 2 * wt k z ^ 2 + wt1 k z + 2 * wt2 k z at hm
      nlinarith only [hstep, hv, hu, hm, hwe]

theorem wt_sq_binary {n k x : ℕ} (hx : x < 3 ^ k) (h2 : wt2 k x = 0) :
    2 * wt n (x ^ 2) ≤ wt k x * (wt k x + 1) := by
  have h := wt_sq12 n k x hx
  have he := wt_eq_add k x
  rw [h2, add_zero] at he
  rw [h2, mul_zero, add_zero, ← he] at h
  nlinarith only [h]

theorem wt_cross_binary {n k l x y : ℕ} (hx : x < 3 ^ k) (hy : y < 3 ^ l)
    (hx2 : wt2 k x = 0) (hy2 : wt2 l y = 0) :
    wt n (2 * x * y) ≤ wt k x * wt l y := by
  have h := wt_cross12 n k l x y hx hy
  have hxe := wt_eq_add k x
  have hye := wt_eq_add l y
  rw [hx2, add_zero] at hxe
  rw [hy2, add_zero] at hye
  rw [← hxe, ← hye] at h
  nlinarith only [h]

end SharpFour
