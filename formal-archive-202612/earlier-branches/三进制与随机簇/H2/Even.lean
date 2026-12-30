import OMAReductions.R_oeis_a402459_R2

/- Standalone prelude. Omit through the end marker when appending to Jacobi.lean. -/
private def repSum (x n : ℕ) : ℕ := ∑ i ∈ Finset.range n, x ^ i

private theorem rep_geom (x n : ℕ) (hx : 1 ≤ x) :
    repSum x n * (x - 1) + 1 = x ^ n := by
  simpa only [repSum, Nat.sub_add_cancel hx] using geom_sum_mul_add (x - 1) n
/- End standalone prelude. -/

/-- Clear the denominator of the complementary factor, staying in ℕ. -/
private theorem even_rep_cross {x : ℕ} (hx : 1 < x) (p : ℕ) :
    repSum (x ^ 2) p * (x + 1) = repSum x p * (x ^ p + 1) := by
  have diff (u : ℕ) : (u + 1) * (u - 1) = u ^ 2 - 1 := by
    simpa only [Nat.one_pow] using (Nat.pow_two_sub_pow_two u 1).symm
  have geom {u : ℕ} (hu : 1 ≤ u) : repSum u p * (u - 1) = u ^ p - 1 :=
    Nat.eq_sub_of_add_eq (rep_geom u p hu)
  apply Nat.mul_right_cancel (Nat.sub_pos_of_lt hx)
  calc
    _ = (x ^ 2) ^ p - 1 := by
      rw [Nat.mul_assoc, diff, geom (Nat.one_le_pow 2 x hx.le)]
    _ = (x ^ p + 1) * (x ^ p - 1) := by
      rw [diff, ← Nat.pow_mul, Nat.pow_mul']
    _ = _ := by
      rw [← geom hx.le, ← Nat.mul_assoc, Nat.mul_comm (x ^ p + 1)]

/-- For odd x and p, the quotient (x^p + 1)/(x + 1) is integral.
Any common divisor with the first factor divides 2, and the first factor is odd. -/
private theorem even_rep_factor {x p : ℕ} (hx : 1 < x) (ho : Odd x) (hp : Odd p) :
    ∃ q : ℕ, repSum (x ^ 2) p = repSum x p * q ∧ (repSum x p).Coprime q := by
  obtain ⟨q, hq⟩ : x + 1 ∣ x ^ p + 1 := by
    simpa only [Nat.one_pow] using hp.nat_add_dvd_pow_add_pow x 1
  refine ⟨q, ?_, ?_⟩
  · apply Nat.mul_right_cancel (Nat.succ_pos x)
    rw [even_rep_cross hx, hq, Nat.mul_comm (x + 1) q, Nat.mul_assoc]
  · have hs : Odd (repSum x p) := by
      have hpow (i : ℕ) : Odd (x ^ i) := ho.pow
      rw [repSum, Finset.odd_sum_iff_odd_card_odd]
      simpa only [hpow, Finset.filter_true, Finset.card_range] using hp
    have hc : (repSum x p).Coprime (x ^ p + 1) := by
      rw [← rep_geom x p hx.le, Nat.add_assoc, Nat.coprime_mul_left_add_right]
      exact hs.coprime_two_right
    rw [hq] at hc
    exact hc.coprime_mul_left_right

/-- In a coprime product equal to p times a square, cancel p on the side it divides. -/
private theorem even_square_split {a b p z : ℕ} (hc : a.Coprime b) (hp : p.Prime)
    (he : a * b = p * z ^ 2) :
    (∃ y : ℕ, a = y ^ 2) ∨ (∃ y : ℕ, a = p * y ^ 2) := by
  have extract {u v : ℕ} (huv : u.Coprime v) (h : u * v = z ^ 2) :
      ∃ y : ℕ, u = y ^ 2 := by
    refine ⟨z.gcd u, ?_⟩
    rw [Nat.pow_two] at h ⊢
    exact (Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul huv h.symm).symm
  have hd : p ∣ a * b := ⟨z ^ 2, he⟩
  rcases hp.dvd_mul.mp hd with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · rw [Nat.mul_assoc] at he
    obtain ⟨y, hy⟩ := extract hc.coprime_mul_left (Nat.mul_left_cancel hp.pos he)
    exact Or.inr ⟨y, by rw [hy]⟩
  · rw [Nat.mul_left_comm] at he
    exact Or.inl (extract hc.coprime_mul_left_right (Nat.mul_left_cancel hp.pos he))

private theorem even_three_pow_four {h : ℕ} (ho : h % 2 = 1) : 3 ^ h % 4 = 3 := by
  rw [show h = 2 * (h / 2) + 1 by omega, Nat.pow_succ, Nat.pow_mul, Nat.mul_mod,
    Nat.pow_mod, show 3 ^ 2 % 4 = 1 by decide, Nat.one_pow]

/-- Descend one factor of 2 at a time. The two inputs are Sections 1 and 2. -/
private theorem even_h2
    (odd_obstruction : ∀ {x p z : ℕ}, 1 < x → x % 4 = 3 → p.Prime → p ≠ 2 →
      repSum x p = p * z ^ 2 → False)
    (no_rep_square : ∀ {b p y : ℕ}, 0 < b → p.Prime → p % 3 = 1 →
      repSum (3 ^ b) p = y ^ 2 → False) :
    OMA.R_oeis_a402459_R2.H2 := by
  intro w p hw _ hp hp3 _ hex _
  obtain ⟨z, hz⟩ := hex
  have hwpos : 0 < w.length := by
    apply List.length_pos_iff.mpr
    intro hnil
    rw [hnil, List.getLast?_nil] at hw
    contradiction
  have hp2 : p ≠ 2 := by omega
  have descent (h z : ℕ) (hh : 0 < h) (he : repSum (3 ^ h) p = p * z ^ 2) : False := by
    induction h using Nat.strongRecOn generalizing z with
    | ind h ih =>
      by_cases ho : h % 2 = 1
      · exact odd_obstruction (Nat.one_lt_pow hh.ne' (by decide : 1 < 3))
          (even_three_pow_four ho) hp hp2 he
      let b := h / 2
      have hb : 0 < b := by omega
      have hlt : b < h := by omega
      have hpow : Odd (3 ^ b) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
      obtain ⟨q, hq, hc⟩ :=
        even_rep_factor (Nat.one_lt_pow hb.ne' (by decide : 1 < 3)) hpow (hp.odd_of_ne_two hp2)
      have hprod : repSum (3 ^ b) p * q = p * z ^ 2 := by
        rw [← hq, ← Nat.pow_mul, show b * 2 = h by omega, he]
      rcases even_square_split hc hp hprod with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact no_rep_square hb hp hp3 hy
      · exact ih b hlt y hb hy
  exact descent w.length z hwpos hz

/- In the assembled file, activate these two lines after the actual lemmas.
theorem OMA.solution : OMA.R_oeis_a402459_R2.H2 := by
  exact even_h2 @odd_obstruction @no_rep_square
-/
