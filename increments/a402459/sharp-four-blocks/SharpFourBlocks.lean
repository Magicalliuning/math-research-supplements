import DigitType

namespace SharpFour

open DenseSquare

/-- Both middle cross terms `2AD` and `2BC` sit in the same window of width
`2k + r + 2`, where `r = l - k = H - 4k`. -/
theorem middle_both {k l n A B C D y : ℕ}
    (ha : A < 3 ^ k) (hb : B < 3 ^ k) (hc : C < 3 ^ l) (hd : D < 3 ^ k)
    (hkl : k ≤ l) (he : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ (2 * k + l) * D) :
    wt n (y ^ 2) + 2 * wt k A * wt k D + 2 * wt k B * wt l C ≤
      2 * k + (l - k) + 2 +
        (wt k A + wt k B + wt l C + wt k D) * (wt k A + wt k B + wt l C + wt k D + 1) := by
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
  have h1 := wt_sq n k A ha
  have h2 := (wt_move (2 * k) n _).trans (wt_sq n k B hb)
  have h3 := (wt_move (4 * k) n _).trans (wt_sq n l C hc)
  have h4 := (wt_move (2 * s) n _).trans (wt_sq n k D hd)
  have h5 := shifted_cross (n := n) ha hb k
  have h6 := shifted_cross (n := n) ha hc (2 * k)
  have h7 := shifted_cross (n := n) hb hd (s + k)
  have h8 := shifted_cross (n := n) hc hd (s + 2 * k)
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

/-- Binary-digit (`{0, 1}` only) version of `middle_both`, saving a factor of 2
on every diagonal and cross term outside the central window. -/
theorem middle_both_binary {k l n A B C D y : ℕ}
    (ha : A < 3 ^ k) (hb : B < 3 ^ k) (hc : C < 3 ^ l) (hd : D < 3 ^ k)
    (ha2 : wt2 k A = 0) (hb2 : wt2 k B = 0) (hc2 : wt2 l C = 0) (hd2 : wt2 k D = 0)
    (hkl : k ≤ l) (he : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ (2 * k + l) * D) :
    2 * wt n (y ^ 2) + 2 * wt k A * wt k D + 2 * wt k B * wt l C ≤
      2 * (2 * k + (l - k) + 2) +
        (wt k A + wt k B + wt l C + wt k D) * (wt k A + wt k B + wt l C + wt k D + 1) := by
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
  have h1 := wt_sq_binary (n := n) ha ha2
  have h2 : 2 * wt n (3 ^ (2 * k) * B ^ 2) ≤ wt k B * (wt k B + 1) :=
    (Nat.mul_le_mul_left 2 (wt_move (2 * k) n _)).trans (wt_sq_binary hb hb2)
  have h3 : 2 * wt n (3 ^ (4 * k) * C ^ 2) ≤ wt l C * (wt l C + 1) :=
    (Nat.mul_le_mul_left 2 (wt_move (4 * k) n _)).trans (wt_sq_binary hc hc2)
  have h4 : 2 * wt n (3 ^ (2 * s) * D ^ 2) ≤ wt k D * (wt k D + 1) :=
    (Nat.mul_le_mul_left 2 (wt_move (2 * s) n _)).trans (wt_sq_binary hd hd2)
  have h5 := (wt_move k n _).trans (wt_cross_binary (n := n) ha hb ha2 hb2)
  have h6 := (wt_move (2 * k) n _).trans (wt_cross_binary (n := n) ha hc ha2 hc2)
  have h7 := (wt_move (s + k) n _).trans (wt_cross_binary (n := n) hb hd hb2 hd2)
  have h8 := (wt_move (s + 2 * k) n _).trans (wt_cross_binary (n := n) hc hd hc2 hd2)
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

/-- Binary-digit lower window. -/
theorem lower_binary {k n A B y : ℕ} (ha : A < 3 ^ k) (hb : B < 3 ^ k)
    (ha2 : wt2 k A = 0) (hb2 : wt2 k B = 0)
    (hk : 2 * k ≤ n) (he : ∃ z, y = A + 3 ^ k * B + 3 ^ (2 * k) * z) :
    2 * wt n (y ^ 2) + 4 * k ≤ 2 * n + wt k A * (wt k A + 1) + 2 * wt k A * wt k B := by
  obtain ⟨z, rfl⟩ := he
  let v := B ^ 2 + 2 * (A + 3 ^ k * B) * z + 3 ^ (2 * k) * z ^ 2
  have eq : (A + 3 ^ k * B + 3 ^ (2 * k) * z) ^ 2 = A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * v := by
    unfold v; rw [mul_comm 2 k, pow_mul]; ring
  have hu : wt n (3 ^ (2 * k) * v) ≤ n - 2 * k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [wt_shift, Nat.add_sub_cancel_left]
    exact wt_le _ _
  rw [eq]
  have h1 := wt_add n (A ^ 2 + 3 ^ k * (2 * A * B)) (3 ^ (2 * k) * v)
  have h2 := wt_add n (A ^ 2) (3 ^ k * (2 * A * B))
  have h3 := wt_sq_binary (n := n) ha ha2
  have h4 := (wt_move k n _).trans (wt_cross_binary (n := n) ha hb ha2 hb2)
  linarith only [h1, h2, h3, h4, hu, hk, Nat.sub_add_cancel hk]

/-- Binary-digit upper window. -/
theorem upper_binary {k l s n C D U y : ℕ} (hc : C < 3 ^ l) (hd : D < 3 ^ k)
    (hc2 : wt2 l C = 0) (hd2 : wt2 k D = 0)
    (hu : U < 3 ^ (2 * k)) (hs : s = 2 * k + l) (hl : k ≤ l)
    (he : y = U + 3 ^ (2 * k) * C + 3 ^ s * D) :
    2 * wt n (y ^ 2) ≤ 4 * s + 2 + wt k D * (wt k D + 1) + 2 * wt k D * wt l C := by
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
  have h3 : 2 * wt n (3 ^ (2 * s) * D ^ 2) ≤ wt k D * (wt k D + 1) :=
    (Nat.mul_le_mul_left 2 (wt_move (2 * s) n _)).trans (wt_sq_binary hd hd2)
  have h4 := (wt_move (s + 2 * k) n _).trans (wt_cross_binary (n := n) hd hc hd2 hc2)
  have h5 := wt_cap hz n
  linarith only [h1, h2, h3, h4, h5]

/-- Combined four-block inequalities with both middle cross terms capped. -/
theorem budgets_both {H k y : ℕ} (hy : y < 3 ^ H) (hk : 4 * k ≤ H) :
    ∃ a b c d : ℕ, wt H y = a + b + c + d ∧
      wt (2 * H) (y ^ 2) + 2 * k ≤ 2 * H + a * (a + 1) + 2 * a * b ∧
      wt (2 * H) (y ^ 2) + 2 * k ≤ 2 * H + 1 + d * (d + 1) + 2 * d * c ∧
      wt (2 * H) (y ^ 2) + 2 * a * d + 2 * b * c ≤
        2 * k + (H - 4 * k) + 2 + wt H y * (wt H y + 1) := by
  let l := H - 3 * k
  have hl : k ≤ l := by omega
  have hh : H = (k + k + l) + k := by omega
  obtain ⟨R, D, hr, hd, er, wr⟩ := cut (k := k + k + l) (l := k) (z := y) (by rwa [← hh])
  obtain ⟨U, C, hu, hc, eu, wu⟩ := cut hr
  obtain ⟨A, B, ha, hb, ev, wv⟩ := cut hu
  have hw : wt H y = wt k A + wt k B + wt l C + wt k D := by rw [hh, wr, wu, wv]
  have he : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ (2 * k + l) * D := by
    rw [er, eu, ev, two_mul]
  refine ⟨_, _, _, _, hw, ?_, ?_, ?_⟩
  · refine lower (n := 2 * H) ha hb (by omega) ⟨C + 3 ^ l * D, ?_⟩
    rw [he, pow_add (3 : ℕ) (2 * k) l]; ring
  · have he' : y = U + 3 ^ (2 * k) * C + 3 ^ (k + k + l) * D := by rw [er, eu, two_mul]
    have h := upper (n := 2 * H) hc hd (k := k) (by rwa [two_mul] : U < 3 ^ (2 * k))
      (by omega : k + k + l = 2 * k + l) hl he'
    omega
  · have h := middle_both (n := 2 * H) ha hb hc hd hl he
    rw [show l - k = H - 4 * k by omega, ← hw] at h
    exact h

/-- Combined four-block inequalities when all ternary digits of `y` lie in `{0, 1}`. -/
theorem budgets_binary {H k y : ℕ} (hy : y < 3 ^ H) (hk : 4 * k ≤ H) (h2 : wt2 H y = 0) :
    ∃ a b c d : ℕ, wt H y = a + b + c + d ∧
      2 * wt (2 * H) (y ^ 2) + 4 * k ≤ 4 * H + a * (a + 1) + 2 * a * b ∧
      2 * wt (2 * H) (y ^ 2) + 4 * k ≤ 4 * H + 2 + d * (d + 1) + 2 * d * c ∧
      2 * wt (2 * H) (y ^ 2) + 2 * a * d + 2 * b * c ≤
        2 * (2 * k + (H - 4 * k) + 2) + wt H y * (wt H y + 1) := by
  let l := H - 3 * k
  have hl : k ≤ l := by omega
  have hh : H = (k + k + l) + k := by omega
  obtain ⟨R, D, hr, hd, er, wr, _, hD2⟩ := cut12 (k := k + k + l) (l := k) (z := y) (by rwa [← hh])
  obtain ⟨U, C, hu, hc, eu, wu, _, hC2⟩ := cut12 hr
  obtain ⟨A, B, ha, hb, ev, wv, _, hB2⟩ := cut12 hu
  have hw : wt H y = wt k A + wt k B + wt l C + wt k D := by rw [hh, wr, wu, wv]
  have hw2 : wt2 H y = wt2 k A + wt2 k B + wt2 l C + wt2 k D := by rw [hh, hD2, hC2, hB2]
  have h2s : wt2 k A = 0 ∧ wt2 k B = 0 ∧ wt2 l C = 0 ∧ wt2 k D = 0 := by omega
  have he : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ (2 * k + l) * D := by
    rw [er, eu, ev, two_mul]
  refine ⟨_, _, _, _, hw, ?_, ?_, ?_⟩
  · have h := lower_binary (n := 2 * H) (y := y) ha hb h2s.1 h2s.2.1 (by omega) ⟨C + 3 ^ l * D, by
      rw [he, pow_add (3 : ℕ) (2 * k) l]; ring⟩
    rwa [show 2 * (2 * H) = 4 * H by ring] at h
  · have he' : y = U + 3 ^ (2 * k) * C + 3 ^ (k + k + l) * D := by rw [er, eu, two_mul]
    have h := upper_binary (n := 2 * H) hc hd h2s.2.2.1 h2s.2.2.2 (k := k)
      (by rwa [two_mul] : U < 3 ^ (2 * k)) (by omega : k + k + l = 2 * k + l) hl he'
    omega
  · have h := middle_both_binary (n := 2 * H) ha hb hc hd h2s.1 h2s.2.1 h2s.2.2.1 h2s.2.2.2 hl he
    rw [show l - k = H - 4 * k by omega, ← hw] at h
    exact h

end SharpFour
