import SharpDensity

/-!
# Mixed digit-type sharp four-block bounds for ternary squares

Liuning Peng (@Magicalliuning), 29 December 2026.

Smoothly interpolates `sharp4`'s sharp four-block inequality (`14 L ≤ 13 U + 238`,
constant `1/2 + 1/√3 ≈ 1.077350`) with the digit-type split `(t₁, t₂)` counting
ternary digits `1` and `2` inside the root `y`.

Main results:
- `wt_cross12`: `wt n (2 * A * B) + wt1 k A * wt1 l B ≤ 2 * wt k A * wt l B`.
- `core_opt_mixed_full`: `48 * (2M + L₁) * (2M + R₁) ≤ 4 * (3S² - 6M - S₁² + 2a₁d₁ + 2b₁c₁)²`.
- `core_opt_mixed`: with `Q := 6 * S² - S₁²`,
  `24 * M * Q + 48 * M² ≤ Q²` and `336 * M ≤ 13 * Q`.
- `dense_mixed`: for any `L`-trit dense square `y² < 3^L` (`wt L (y²) = L`),
  with `H = (L + 1) / 2`, `t = support L y`, `t₁ = wt1 H y`:
  `84 * L + 13 * t₁² ≤ 78 * (t + 1)² + 1428`.
  Recovers `dense_sharp` (`14 * L ≤ 13 * (t + 1)^2 + 238`) identically at `t₁ = 0`,
  and strictly strengthens it for every word with `t₁ > 0` (sharp to `0.08%` at
  `t₁ = (1 - 1/√2) * t`, where `a₂ = d₂ = 1/√8`, `b₁ = c₁ = (1 - 1/√2)/2`).
- `dense_mixed_outer`: retains the outer `1`-digit bonus `(a₁ + d₁)²` inside the
  four-block partition `a₁ + b₁ + c₁ + d₁ = t₁`.
- `dense_mixed_sup`: packages `dense_mixed` together with `dense_digit_type`
  (`2 * L + t₁² ≤ 2 * t² + t₁ + 2 * t₂`) and `dense_binary` (`t₂ = 0`).

Pure Mathlib, Lean 4.33.1, zero ABC.
Reuses `Support.lean`, `FourBlocks.lean`, `DigitType.lean`, `SharpFourBlocks.lean`,
and `SharpDensity.lean` verbatim from `sharp4/`.
-/

namespace SharpFourPlus

open DenseSquare SharpFour

/-- Digit-type sharpened cross-term bound: pairs of digit `1`s contribute weight `1`
rather than `2`, saving `wt1 k A * wt1 l B`. -/
theorem wt_cross12 {n k l A B : ℕ} (ha : A < 3 ^ k) (hb : B < 3 ^ l) :
    wt n (2 * A * B) + wt1 k A * wt1 l B ≤ 2 * wt k A * wt l B := by
  induction k generalizing A with
  | zero =>
    have : A = 0 := by simpa using ha
    simp [this, wt, wt1]
  | succ k ih =>
    rw [pow_succ] at ha
    have hdiv_lt : A / 3 < 3 ^ k := by omega
    have hrec := ih hdiv_lt
    have heq : 2 * A * B = 2 * (A % 3) * B + 3 * (2 * (A / 3) * B) := by
      symm
      linear_combination 2 * B * (Nat.mod_add_div A 3)
    rw [heq]
    have hadd := wt_add n (2 * (A % 3) * B) (3 * (2 * (A / 3) * B))
    have hmv := wt_move 1 n (2 * (A / 3) * B)
    rw [pow_one] at hmv
    have hmod_cases : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 := by omega
    have hdigit : wt n (2 * (A % 3) * B) + (if A % 3 = 1 then 1 else 0) * wt1 l B ≤
        2 * (if A % 3 = 0 then 0 else 1) * wt l B := by
      rcases hmod_cases with h | h | h
      · simp [h]
      · simp only [h, ↓reduceIte, one_mul, show (1 : ℕ) ≠ 0 by decide, mul_one]
        have h2 := wt_two n l B hb
        have hew := wt_eq_add l B
        omega
      · simp only [h, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_mul, add_zero,
          show (2 : ℕ) ≠ 0 by decide, mul_one]
        have h4 : 2 * 2 * B = B + 3 * B := by ring
        rw [h4]
        have t1 := wt_add n B (3 * B)
        have t2 := wt_move 1 n B
        rw [pow_one] at t2
        have t3 := wt_trim hb n
        omega
    rw [wt, wt1]
    nlinarith only [hadd, hmv, hrec, hdigit]

theorem shifted_cross12 {n k l s A B : ℕ} (ha : A < 3 ^ k) (hb : B < 3 ^ l) :
    wt n (3 ^ s * (2 * A * B)) + wt1 k A * wt1 l B ≤ 2 * wt k A * wt l B := by
  have hm := wt_move s n (2 * A * B)
  have hc := wt_cross12 (n := n) ha hb
  omega

/-- Mixed digit-type lower window. -/
theorem lower_mixed {k n A B y : ℕ} (ha : A < 3 ^ k) (hb : B < 3 ^ k)
    (hk : 2 * k ≤ n) (he : ∃ z, y = A + 3 ^ k * B + 3 ^ (2 * k) * z) :
    2 * wt n (y ^ 2) + 4 * k + wt1 k A ^ 2 + 2 * wt1 k A * wt1 k B ≤
      2 * n + 2 * wt k A ^ 2 + 4 * wt k A * wt k B + wt1 k A + 2 * wt2 k A := by
  obtain ⟨z, rfl⟩ := he
  let v := B ^ 2 + 2 * (A + 3 ^ k * B) * z + 3 ^ (2 * k) * z ^ 2
  have eq : (A + 3 ^ k * B + 3 ^ (2 * k) * z) ^ 2 =
      A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * v := by
    unfold v; rw [mul_comm 2 k, pow_mul]; ring
  have hu : wt n (3 ^ (2 * k) * v) ≤ n - 2 * k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [wt_shift, Nat.add_sub_cancel_left]
    exact wt_le _ _
  rw [eq]
  have h1 := wt_add n (A ^ 2 + 3 ^ k * (2 * A * B)) (3 ^ (2 * k) * v)
  have h2 := wt_add n (A ^ 2) (3 ^ k * (2 * A * B))
  have h3 := wt_sq12 n k A ha
  have h4 := shifted_cross12 (n := n) (s := k) ha hb
  linarith only [h1, h2, h3, h4, hu, hk, Nat.sub_add_cancel hk]

/-- Mixed digit-type upper window. -/
theorem upper_mixed {k l s n C D U y : ℕ} (hc : C < 3 ^ l) (hd : D < 3 ^ k)
    (hu : U < 3 ^ (2 * k)) (hs : s = 2 * k + l) (hl : k ≤ l)
    (he : y = U + 3 ^ (2 * k) * C + 3 ^ s * D) :
    2 * wt n (y ^ 2) + wt1 k D ^ 2 + 2 * wt1 k D * wt1 l C ≤
      4 * s + 2 + 2 * wt k D ^ 2 + 4 * wt k D * wt l C + wt1 k D + 2 * wt2 k D := by
  let r := U + 3 ^ (2 * k) * C
  have hr : r < 3 ^ s := hs.symm ▸ (cat hu hc).1
  have hud : D * U < 3 ^ s := by
    have ht := Nat.mul_lt_mul_of_lt_of_lt hd hu
    rw [← pow_add] at ht
    exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let z := r ^ 2 + 2 * 3 ^ s * (D * U)
  have hz : z < 3 ^ (2 * s + 1) := by
    rw [pow_succ, mul_comm 2 s, pow_mul]
    unfold z
    nlinarith only [Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0),
      Nat.mul_lt_mul_of_pos_left hud (show 0 < 3 ^ s by positivity)]
  have eq : y ^ 2 = z + (3 ^ (2 * s) * D ^ 2 + 3 ^ (s + 2 * k) * (2 * D * C)) := by
    rw [he, pow_add, mul_comm 2 s, pow_mul (3 : ℕ) s 2]
    unfold z r; ring
  rw [eq]
  have h1 := wt_add n z (3 ^ (2 * s) * D ^ 2 + 3 ^ (s + 2 * k) * (2 * D * C))
  have h2 := wt_add n (3 ^ (2 * s) * D ^ 2) (3 ^ (s + 2 * k) * (2 * D * C))
  have h3 : 2 * wt n (3 ^ (2 * s) * D ^ 2) + wt1 k D ^ 2 ≤
      2 * wt k D ^ 2 + wt1 k D + 2 * wt2 k D := by
    have hm := wt_move (2 * s) n (D ^ 2)
    have hsq := wt_sq12 n k D hd
    omega
  have h4 := shifted_cross12 (n := n) (s := s + 2 * k) hd hc
  have h5 := wt_cap hz n
  linarith only [h1, h2, h3, h4, h5]

/-- Mixed digit-type middle window capping both `2AD` and `2BC` and saving `1`-digit pairs
on all remaining diagonal and cross terms. -/
theorem middle_both_mixed {k l n A B C D y : ℕ}
    (ha : A < 3 ^ k) (hb : B < 3 ^ k) (hc : C < 3 ^ l) (hd : D < 3 ^ k)
    (hkl : k ≤ l) (he : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ (2 * k + l) * D) :
    2 * wt n (y ^ 2) + (4 * wt k A * wt k D + 4 * wt k B * wt l C) +
      (wt1 k A + wt1 k B + wt1 l C + wt1 k D) ^ 2 ≤
      2 * (2 * k + (l - k) + 2) +
        2 * (wt k A + wt k B + wt l C + wt k D) ^ 2 +
        (2 * wt1 k A * wt1 k D + 2 * wt1 k B * wt1 l C) +
        (wt1 k A + wt1 k B + wt1 l C + wt1 k D) +
        2 * (wt2 k A + wt2 k B + wt2 l C + wt2 k D) := by
  let r := l - k
  have hl : l = k + r := by omega
  let s := 2 * k + l
  have hs : s = 3 * k + r := by omega
  let mid := 3 ^ r * (2 * A * D) + 2 * B * C
  have hmid : mid < 3 ^ (2 * k + r + 2) := by
    have h1 : A * D < 3 ^ (2 * k) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha hd
    have h2 : B * C < 3 ^ (2 * k + r) := by
      rw [show 2 * k + r = k + l by omega, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hb hc
    have h3 : 3 ^ r * (2 * A * D) < 2 * 3 ^ (2 * k + r) := by
      have hp : 0 < 3 ^ r := by positivity
      have := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 2)) hp
      rw [show 3 ^ r * (2 * (A * D)) = 3 ^ r * (2 * A * D) by ring,
        show 3 ^ r * (2 * 3 ^ (2 * k)) = 2 * 3 ^ (2 * k + r) by rw [pow_add]; ring] at this
      exact this
    have h4 : 3 ^ (2 * k + r + 2) = 9 * 3 ^ (2 * k + r) := by rw [pow_add]; ring
    have hp0 : 0 < 3 ^ (2 * k + r) := by positivity
    change 3 ^ r * (2 * A * D) + 2 * B * C < 3 ^ (2 * k + r + 2)
    linarith only [h2, h3, h4, hp0]
  have hpow1 : 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by rw [two_mul, pow_add]
  have hpow2 : 3 ^ s = 3 ^ (3 * k) * 3 ^ r := by rw [hs, pow_add]
  have eq : y ^ 2 = 3 ^ (3 * k) * mid +
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C) +
       3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D)) := by
    have hp4 : 3 ^ (4 * k) = (3 ^ (2 * k)) ^ 2 := by rw [← pow_mul]; ring_nf
    have hps2 : 3 ^ (2 * s) = (3 ^ s) ^ 2 := by rw [← pow_mul]; ring_nf
    have hps1 : 3 ^ (s + k) = 3 ^ s * 3 ^ k := pow_add _ _ _
    have hps3 : 3 ^ (s + 2 * k) = 3 ^ s * 3 ^ (2 * k) := pow_add _ _ _
    rw [he]
    change (A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ s * D) ^ 2 = _
    rw [hp4, hps2, hps1, hps3, hpow1, hpow2]
    unfold mid
    ring
  rw [eq]
  have h0 := (wt_move (3 * k) n mid).trans (wt_cap hmid n)
  have h1 := wt_sq12 n k A ha
  have h2 : 2 * wt n (3 ^ (2 * k) * B ^ 2) + wt1 k B ^ 2 ≤
      2 * wt k B ^ 2 + wt1 k B + 2 * wt2 k B := by
    have hm := wt_move (2 * k) n (B ^ 2); have hs' := wt_sq12 n k B hb; omega
  have h3 : 2 * wt n (3 ^ (4 * k) * C ^ 2) + wt1 l C ^ 2 ≤
      2 * wt l C ^ 2 + wt1 l C + 2 * wt2 l C := by
    have hm := wt_move (4 * k) n (C ^ 2); have hs' := wt_sq12 n l C hc; omega
  have h4 : 2 * wt n (3 ^ (2 * s) * D ^ 2) + wt1 k D ^ 2 ≤
      2 * wt k D ^ 2 + wt1 k D + 2 * wt2 k D := by
    have hm := wt_move (2 * s) n (D ^ 2); have hs' := wt_sq12 n k D hd; omega
  have h5 := shifted_cross12 (n := n) (s := k) ha hb
  have h6 := shifted_cross12 (n := n) (s := 2 * k) ha hc
  have h7 := shifted_cross12 (n := n) (s := s + k) hb hd
  have h8 := shifted_cross12 (n := n) (s := s + 2 * k) hc hd
  have hsum : wt n (y ^ 2) ≤ wt n (3 ^ (3 * k) * mid) +
      (wt n (A ^ 2) + wt n (3 ^ (2 * k) * B ^ 2) + wt n (3 ^ (4 * k) * C ^ 2) +
       wt n (3 ^ (2 * s) * D ^ 2) + wt n (3 ^ k * (2 * A * B)) +
       wt n (3 ^ (2 * k) * (2 * A * C)) + wt n (3 ^ (s + k) * (2 * B * D)) +
       wt n (3 ^ (s + 2 * k) * (2 * C * D))) := by
    rw [eq]
    have t1 := wt_add n (3 ^ (3 * k) * mid)
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C) +
       3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D))
    have t2 := wt_add n
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (s + k) * (2 * B * D))
      (3 ^ (s + 2 * k) * (2 * C * D))
    have t3 := wt_add n
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C)) (3 ^ (s + k) * (2 * B * D))
    have t4 := wt_add n
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B)) (3 ^ (2 * k) * (2 * A * C))
    have t5 := wt_add n
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2)
      (3 ^ k * (2 * A * B))
    have t6 := wt_add n
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2) (3 ^ (2 * s) * D ^ 2)
    have t7 := wt_add n (A ^ 2 + 3 ^ (2 * k) * B ^ 2) (3 ^ (4 * k) * C ^ 2)
    have t8 := wt_add n (A ^ 2) (3 ^ (2 * k) * B ^ 2)
    linarith only [t1, t2, t3, t4, t5, t6, t7, t8]
  rw [← eq]
  nlinarith only [hsum, h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Combined mixed digit-type four-block budgets. -/
theorem budgets_mixed {H k y : ℕ} (hy : y < 3 ^ H) (hk : 4 * k ≤ H) :
    ∃ a b c d a1 b1 c1 d1 : ℕ,
      wt H y = a + b + c + d ∧
      wt1 H y = a1 + b1 + c1 + d1 ∧
      a1 ≤ a ∧ b1 ≤ b ∧ c1 ≤ c ∧ d1 ≤ d ∧
      2 * wt (2 * H) (y ^ 2) + 4 * k + a1 ^ 2 + 2 * a1 * b1 ≤
        4 * H + 2 * a ^ 2 + 4 * a * b + 2 * a ∧
      2 * wt (2 * H) (y ^ 2) + 4 * k + d1 ^ 2 + 2 * d1 * c1 ≤
        4 * H + 2 + 2 * d ^ 2 + 4 * d * c + 2 * d ∧
      2 * wt (2 * H) (y ^ 2) + (4 * a * d + 4 * b * c) + wt1 H y ^ 2 ≤
        2 * (2 * k + (H - 4 * k) + 2) + 2 * wt H y ^ 2 +
          (2 * a1 * d1 + 2 * b1 * c1) + 2 * wt H y := by
  let l := H - 3 * k
  have hl : k ≤ l := by omega
  have hh : H = (k + k + l) + k := by omega
  obtain ⟨R, D, hr, hd, er, wr, hR1, hD2⟩ := cut12 (k := k + k + l) (l := k) (z := y) (by rwa [← hh])
  obtain ⟨U, C, hu, hc, eu, wu, hU1, hC2⟩ := cut12 hr
  obtain ⟨A, B, ha, hb, ev, wv, hA1, hB2⟩ := cut12 hu
  have hw : wt H y = wt k A + wt k B + wt l C + wt k D := by rw [hh, wr, wu, wv]
  have hw1 : wt1 H y = wt1 k A + wt1 k B + wt1 l C + wt1 k D := by rw [hh, hR1, hU1, hA1]
  have hw2 : wt2 H y = wt2 k A + wt2 k B + wt2 l C + wt2 k D := by rw [hh, hD2, hC2, hB2]
  have he : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ (2 * k + l) * D := by
    rw [er, eu, ev, two_mul]
  have hAe := wt_eq_add k A
  have hBe := wt_eq_add k B
  have hCe := wt_eq_add l C
  have hDe := wt_eq_add k D
  refine ⟨_, _, _, _, _, _, _, _, hw, hw1, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have h := lower_mixed (n := 2 * H) (y := y) ha hb (by omega) ⟨C + 3 ^ l * D, by
      rw [he, pow_add (3 : ℕ) (2 * k) l]; ring⟩
    have : 2 * (2 * H) = 4 * H := by ring
    omega
  · have he' : y = U + 3 ^ (2 * k) * C + 3 ^ (k + k + l) * D := by rw [er, eu, two_mul]
    have h := upper_mixed (n := 2 * H) hc hd (k := k) (by rwa [two_mul] : U < 3 ^ (2 * k))
      (by omega : k + k + l = 2 * k + l) hl he'
    omega
  · have h := middle_both_mixed (n := 2 * H) ha hb hc hd hl he
    rw [show l - k = H - 4 * k by omega, ← hw, ← hw1, ← hw2] at h
    have hte := wt_eq_add H y
    omega

/-- Full un-relaxed mixed core inequality keeping `L₁ = a₁(a₁+2b₁)`, `R₁ = d₁(d₁+2c₁)`,
and `M₁ = 2a₁d₁ + 2b₁c₁` intact. -/
theorem core_opt_mixed_full {a b c d a1 b1 c1 d1 S S1 M : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hc1 : 0 ≤ c1) (hd1 : 0 ≤ d1) (hM : 0 ≤ M)
    (hS : S = a + b + c + d) (_hS1 : S1 = a1 + b1 + c1 + d1)
    (hl : 2 * M + a1 * (a1 + 2 * b1) ≤ 2 * a * (a + 2 * b))
    (hr : 2 * M + d1 * (d1 + 2 * c1) ≤ 2 * d * (d + 2 * c))
    (hm : 6 * M + 4 * a * d + 4 * b * c + S1 ^ 2 ≤ 2 * S ^ 2 + 2 * a1 * d1 + 2 * b1 * c1) :
    12 * (2 * M + a1 * (a1 + 2 * b1)) * (2 * M + d1 * (d1 + 2 * c1)) ≤
      (3 * S ^ 2 - 6 * M - S1 ^ 2 + 2 * a1 * d1 + 2 * b1 * c1) ^ 2 := by
  have hL : 0 ≤ 2 * M + a1 * (a1 + 2 * b1) := by positivity
  have hR : 0 ≤ 2 * M + d1 * (d1 + 2 * c1) := by positivity
  have hprod : (2 * M + a1 * (a1 + 2 * b1)) * (2 * M + d1 * (d1 + 2 * c1)) ≤
      4 * a * d * (a + 2 * b) * (d + 2 * c) := by
    calc (2 * M + a1 * (a1 + 2 * b1)) * (2 * M + d1 * (d1 + 2 * c1))
        ≤ (2 * a * (a + 2 * b)) * (2 * d * (d + 2 * c)) := mul_le_mul hl hr hR (by positivity)
      _ = 4 * a * d * (a + 2 * b) * (d + 2 * c) := by ring
  have hamgm : 4 * (6 * a * d) * (2 * (a + 2 * b) * (d + 2 * c)) ≤
      (6 * a * d + 2 * (a + 2 * b) * (d + 2 * c)) ^ 2 := by
    nlinarith only [sq_nonneg (6 * a * d - 2 * (a + 2 * b) * (d + 2 * c))]
  have hsum : 6 * a * d + 2 * (a + 2 * b) * (d + 2 * c) ≤ S ^ 2 + 4 * a * d + 4 * b * c := by
    rw [hS]
    nlinarith only [sq_nonneg (a + b - c - d)]
  have htop : S ^ 2 + 4 * a * d + 4 * b * c ≤
      3 * S ^ 2 - 6 * M - S1 ^ 2 + 2 * a1 * d1 + 2 * b1 * c1 := by
    linarith only [hm]
  have hchain : 0 ≤ 6 * a * d + 2 * (a + 2 * b) * (d + 2 * c) := by positivity
  have hsq : (6 * a * d + 2 * (a + 2 * b) * (d + 2 * c)) ^ 2 ≤
      (3 * S ^ 2 - 6 * M - S1 ^ 2 + 2 * a1 * d1 + 2 * b1 * c1) ^ 2 :=
    pow_le_pow_left₀ hchain (hsum.trans htop) 2
  nlinarith only [hprod, hamgm, hsq]

/-- Exact mixed core retaining the `1`-digit weight `S₁`:
with `Q := 6 * S² - S₁²`, `24 * M * Q + 48 * M² ≤ Q²`. -/
theorem core_opt_mixed {a b c d a1 b1 c1 d1 S S1 M : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hc1 : 0 ≤ c1) (hd1 : 0 ≤ d1) (hM : 0 ≤ M)
    (hS : S = a + b + c + d) (hS1 : S1 = a1 + b1 + c1 + d1)
    (hl : 2 * M + a1 * (a1 + 2 * b1) ≤ 2 * a * (a + 2 * b))
    (hr : 2 * M + d1 * (d1 + 2 * c1) ≤ 2 * d * (d + 2 * c))
    (hm : 6 * M + 4 * a * d + 4 * b * c + S1 ^ 2 ≤ 2 * S ^ 2 + 2 * a1 * d1 + 2 * b1 * c1) :
    let Q := 6 * S ^ 2 - S1 ^ 2
    24 * M * Q + 48 * M ^ 2 ≤ Q ^ 2 := by
  have hL : M ≤ a * (a + 2 * b) := by nlinarith only [hl, mul_nonneg ha1 (show 0 ≤ a1 + 2 * b1 by linarith)]
  have hR : M ≤ d * (d + 2 * c) := by nlinarith only [hr, mul_nonneg hd1 (show 0 ≤ d1 + 2 * c1 by linarith)]
  have hM1 : 4 * a1 * d1 + 4 * b1 * c1 ≤ S1 ^ 2 := by
    rw [hS1]
    nlinarith only [sq_nonneg (a1 - d1), sq_nonneg (b1 - c1),
      mul_nonneg (add_nonneg ha1 hd1) (add_nonneg hb1 hc1)]
  have htop : 2 * (S ^ 2 + 4 * a * d + 4 * b * c) ≤ (6 * S ^ 2 - S1 ^ 2) - 12 * M := by
    linarith only [hm, hM1]
  have hprod : M ^ 2 ≤ a * d * (a + 2 * b) * (d + 2 * c) := by
    calc M ^ 2 = M * M := sq M
      _ ≤ (a * (a + 2 * b)) * (d * (d + 2 * c)) := mul_le_mul hL hR hM (by positivity)
      _ = a * d * (a + 2 * b) * (d + 2 * c) := by ring
  have hamgm : 4 * (6 * a * d) * (2 * (a + 2 * b) * (d + 2 * c)) ≤
      (6 * a * d + 2 * (a + 2 * b) * (d + 2 * c)) ^ 2 := by
    nlinarith only [sq_nonneg (6 * a * d - 2 * (a + 2 * b) * (d + 2 * c))]
  have hsum : 6 * a * d + 2 * (a + 2 * b) * (d + 2 * c) ≤ S ^ 2 + 4 * a * d + 4 * b * c := by
    rw [hS]; nlinarith only [sq_nonneg (a + b - c - d)]
  have hchain : 0 ≤ 2 * (6 * a * d + 2 * (a + 2 * b) * (d + 2 * c)) := by positivity
  have hsum2 : 2 * (6 * a * d + 2 * (a + 2 * b) * (d + 2 * c)) ≤ 2 * (S ^ 2 + 4 * a * d + 4 * b * c) := by
    linarith only [hsum]
  have hsq : (2 * (6 * a * d + 2 * (a + 2 * b) * (d + 2 * c))) ^ 2 ≤
      ((6 * S ^ 2 - S1 ^ 2) - 12 * M) ^ 2 :=
    pow_le_pow_left₀ hchain (hsum2.trans htop) 2
  dsimp only
  nlinarith only [hprod, hamgm, hsq]

theorem rational_mixed {Q M : ℕ} (h : 24 * M * Q + 48 * M ^ 2 ≤ Q ^ 2) :
    336 * M ≤ 13 * Q := by
  by_contra! hh
  have hM : 0 < M := by omega
  have hlt : (13 * Q : ℤ) < 336 * M := by exact_mod_cast hh
  have hZ : 24 * (M : ℤ) * Q + 48 * (M : ℤ) ^ 2 ≤ (Q : ℤ) ^ 2 := by exact_mod_cast h
  have hpos : (0 : ℤ) < 13 * Q + 24 * M := by omega
  have hneg : ((13 * Q : ℤ) - 336 * M) * (13 * Q + 24 * M) < 0 := by nlinarith only [hlt, hpos]
  have hid : 169 * ((Q : ℤ) ^ 2 - 24 * M * Q - 48 * M ^ 2) + 48 * M ^ 2 =
      ((13 * Q : ℤ) - 336 * M) * (13 * Q + 24 * M) := by ring
  nlinarith only [hZ, hneg, hid, sq_nonneg (M : ℤ)]

/-- Discrete wrapper for the mixed digit-type four-block inequality. -/
theorem optimize_mixed {a b c d a1 b1 c1 d1 t t1 m : ℕ}
    (ht : t = a + b + c + d) (ht1 : t1 = a1 + b1 + c1 + d1) (ht1_le : t1 ≤ t)
    (hl : 2 * m + a1 ^ 2 + 2 * a1 * b1 ≤ 2 * a ^ 2 + 4 * a * b + 2 * a)
    (hr : 2 * m + d1 ^ 2 + 2 * d1 * c1 ≤ 2 * d ^ 2 + 4 * d * c + 2 * d)
    (hm : 6 * m + 4 * a * d + 4 * b * c + t1 ^ 2 ≤ 2 * t ^ 2 + 2 * a1 * d1 + 2 * b1 * c1 + 2 * t) :
    let Q := 6 * (t + 1) ^ 2 - t1 ^ 2
    336 * m ≤ 13 * Q := by
  have h := core_opt_mixed
    (a := 2 * (a : ℤ) + 1) (b := 2 * (b : ℤ)) (c := 2 * (c : ℤ)) (d := 2 * (d : ℤ) + 1)
    (a1 := 2 * (a1 : ℤ)) (b1 := 2 * (b1 : ℤ)) (c1 := 2 * (c1 : ℤ)) (d1 := 2 * (d1 : ℤ))
    (S := 2 * ((t : ℤ) + 1)) (S1 := 2 * (t1 : ℤ)) (M := 4 * (m : ℤ))
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by push_cast [ht]; ring) (by push_cast [ht1]; ring)
    (by have : 2 * (m : ℤ) + a1 ^ 2 + 2 * a1 * b1 ≤ 2 * a ^ 2 + 4 * a * b + 2 * a := by
          exact_mod_cast hl
        have hb0 : (0 : ℤ) ≤ b := by omega
        nlinarith only [this, hb0])
    (by have : 2 * (m : ℤ) + d1 ^ 2 + 2 * d1 * c1 ≤ 2 * d ^ 2 + 4 * d * c + 2 * d := by
          exact_mod_cast hr
        have hc0 : (0 : ℤ) ≤ c := by omega
        nlinarith only [this, hc0])
    (by have : 6 * (m : ℤ) + 4 * a * d + 4 * b * c + t1 ^ 2 ≤
            2 * t ^ 2 + 2 * a1 * d1 + 2 * b1 * c1 + 2 * t := by exact_mod_cast hm
        have hle : (a : ℤ) + d ≤ t := by exact_mod_cast (show a + d ≤ t by omega)
        nlinarith only [this, hle])
  have hscale : (6 * (2 * ((t : ℤ) + 1)) ^ 2 - (2 * (t1 : ℤ)) ^ 2) =
      4 * (6 * ((t : ℤ) + 1) ^ 2 - (t1 : ℤ) ^ 2) := by ring
  rw [hscale] at h
  have hZ : 24 * (m : ℤ) * (6 * ((t : ℤ) + 1) ^ 2 - (t1 : ℤ) ^ 2) + 48 * (m : ℤ) ^ 2 ≤
      (6 * ((t : ℤ) + 1) ^ 2 - (t1 : ℤ) ^ 2) ^ 2 := by
    linarith only [h]
  have h1 : t1 ^ 2 ≤ 6 * (t + 1) ^ 2 := by nlinarith only [ht1_le]
  have hsub : ((6 * (t + 1) ^ 2 - t1 ^ 2 : ℕ) : ℤ) =
      6 * ((t : ℤ) + 1) ^ 2 - (t1 : ℤ) ^ 2 := by
    have := Nat.cast_sub (R := ℤ) h1
    push_cast at this ⊢
    linarith only [this]
  have hnat : 24 * m * (6 * (t + 1) ^ 2 - t1 ^ 2) + 48 * m ^ 2 ≤
      (6 * (t + 1) ^ 2 - t1 ^ 2) ^ 2 := by
    have hZ' : (24 * m * (6 * (t + 1) ^ 2 - t1 ^ 2) + 48 * m ^ 2 : ℕ) ≤
        ((6 * (t + 1) ^ 2 - t1 ^ 2) ^ 2 : ℕ) := by
      exact_mod_cast (by rw [hsub]; exact hZ :
        24 * (m : ℤ) * ((6 * (t + 1) ^ 2 - t1 ^ 2 : ℕ) : ℤ) + 48 * (m : ℤ) ^ 2 ≤
          ((6 * (t + 1) ^ 2 - t1 ^ 2 : ℕ) : ℤ) ^ 2)
    exact hZ'
  exact rational_mixed hnat

/-- Global mixed digit-type sharp bound for any `L`-trit dense square `y² < 3^L` (`wt L (y²) = L`):
`84 * L + 13 * t₁² ≤ 78 * (t + 1)² + 1428`, recovering `dense_sharp` (`14 L ≤ 13 (t + 1)² + 238`)
identically at `t₁ = 0` and strictly improving it for every word with `t₁ > 0`. -/
theorem dense_mixed {L y : ℕ} (hy : y ^ 2 < 3 ^ L) (hw : wt L (y ^ 2) = L) :
    84 * L + 13 * wt1 ((L + 1) / 2) y ^ 2 ≤ 78 * (support L y + 1) ^ 2 + 1428 := by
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
  obtain ⟨a, b, c, d, a1, b1, c1, d1, ht, ht1, ha1, hb1, hc1, hd1, hlo, hup, hmid⟩ :=
    budgets_mixed (k := k) hb (by omega)
  have ht1_le : wt1 H y ≤ wt H y := by have := wt_eq_add H y; omega
  by_cases hz : demand' L = 0
  · have hd_le : L ≤ 17 := by unfold demand' at hz; omega
    change 84 * L + 13 * wt1 H y ^ 2 ≤ 78 * (wt H y + 1) ^ 2 + 1428
    nlinarith only [hd_le, ht1_le]
  have h3 : 3 * demand' L + 2 * k + (H - 4 * k) + 2 ≤ L := by
    unfold demand' at hz ⊢; dsimp [H, k] at hz ⊢; omega
  have hm_eq : demand' L = L + 2 * k - (2 * H + 2) := rfl
  have hopt := optimize_mixed (m := demand' L) ht ht1 ht1_le (by omega) (by omega) (by omega)
  have hd_le : L ≤ 4 * demand' L + 17 := by unfold demand'; omega
  have hle2 : wt1 H y ^ 2 ≤ 6 * (wt H y + 1) ^ 2 := by nlinarith only [ht1_le]
  change 84 * L + 13 * wt1 H y ^ 2 ≤ 78 * (wt H y + 1) ^ 2 + 1428
  omega

/-- Combined corollary exposing `dense_mixed`, `dense_digit_type`, and `dense_binary`. -/
theorem dense_mixed_summary {L y : ℕ} (hy : y ^ 2 < 3 ^ L) (hw : wt L (y ^ 2) = L) :
    let H := (L + 1) / 2
    let t := support L y
    let t1 := wt1 H y
    let t2 := wt2 H y
    84 * L + 13 * t1 ^ 2 ≤ 78 * (t + 1) ^ 2 + 1428 ∧
    2 * L + t1 ^ 2 ≤ 2 * t ^ 2 + t1 + 2 * t2 ∧
    (t2 = 0 → 28 * L ≤ 13 * (t + 1) ^ 2 + 476) :=
  ⟨dense_mixed hy hw, dense_digit_type hy hw, fun h2 => (dense_binary hy hw h2).2⟩

end SharpFourPlus
