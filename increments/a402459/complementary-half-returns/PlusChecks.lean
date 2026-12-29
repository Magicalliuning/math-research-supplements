import PlusApps

namespace HalfRepeat

-- When g = gcd(x, y) = 1, PlusReturns already implies Returns (since j < 4 and 3 ∤ j force j ∈ {1, 2}).
theorem coprime_plus_implies_minus {n x y : ℕ} (hn : 2 ≤ n)
    (he : 2 * y ^ 2 + 1 = 2 * x ^ 2 + (3 ^ n) ^ 2) (hx : 2 * x ^ 2 < (3 ^ n) ^ 2)
    (hg : Nat.gcd x y = 1) (hp : PlusReturns n x y) :
    Returns n x y := by
  have hH : 9 ≤ 3 ^ n := (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)
  have hyx : x < y := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  have hy : y < 3 ^ n := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  have hx4 : 4 * x < 3 * 3 ^ n := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith only [hx, this]
  have aux (p q : ℕ) (hs : Sides x y p q) (hdiv : p ∣ 3 ^ n + 1) : q ∣ 3 ^ n - 1 := by
    obtain ⟨j, hj⟩ := hdiv
    have hc := pair hs he hx
    have h1 : 2 * p * q + 1 = (3 ^ n) ^ 2 := hc.elim (fun a => a.1) (fun a => a.1)
    have hp_pos : 0 < p := by
      by_contra! hz; rw [show p = 0 by omega] at h1; nlinarith
    have hj_pos : 0 < j := by
      by_contra! hz; rw [show j = 0 by omega, mul_zero] at hj; omega
    have hj3 : ¬ 3 ∣ j := by
      intro h3
      have := dvd_mul_of_dvd_right h3 p
      rw [← hj] at this
      have := dvd_pow_self 3 (by omega : n ≠ 0)
      omega
    have hk : 2 * q = j * (3 ^ n - 1) := by
      apply Nat.eq_of_mul_eq_mul_left hp_pos
      have hH2 : (3 ^ n - 1) * (3 ^ n + 1) = (3 ^ n) ^ 2 - 1 := by
        have := Nat.sq_sub_sq (3 ^ n) 1; rw [mul_comm]; simpa using this.symm
      have h2pq : 2 * p * q = (3 ^ n - 1) * (3 ^ n + 1) := by omega
      calc p * (2 * q) = 2 * p * q := by ring
        _ = (3 ^ n - 1) * (3 ^ n + 1) := h2pq
        _ = (p * j) * (3 ^ n - 1) := by rw [← hj]; ring
        _ = p * (j * (3 ^ n - 1)) := by ring
    have hq : q < 2 * (3 ^ n - 1) := by
      rcases hs with ⟨_, rfl⟩ | ⟨hsub, _⟩ <;> omega
    have hj_lt : j < 4 := by
      by_contra! hle
      have := Nat.mul_le_mul_right (3 ^ n - 1) hle
      omega
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl
    · exact ⟨2, by omega⟩
    · exact ⟨1, by omega⟩
  unfold PlusReturns at hp
  unfold Returns
  rw [hg] at hp ⊢
  simp only [Nat.div_one] at hp ⊢
  rcases hp with h | h
  · exact Or.inr (aux (y - x) (y + x) (Or.inl ⟨by omega, rfl⟩) h)
  · exact Or.inl (aux (y + x) (y - x) (Or.inr ⟨by omega, rfl⟩) h)

end HalfRepeat
