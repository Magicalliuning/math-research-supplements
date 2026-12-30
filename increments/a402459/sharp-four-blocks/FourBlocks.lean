import Support

namespace DenseSquare

/-- Concatenation in least-significant-first order. -/
theorem cat {x y k l : ℕ} (hx : x < 3^k) (hy : y < 3^l) :
    x + 3^k*y < 3^(k+l) ∧ wt (k+l) (x+3^k*y) = wt k x + wt l y := by
  constructor
  · rw [pow_add]
    have := Nat.mul_le_mul_left (3^k) (Nat.succ_le_of_lt hy)
    rw [Nat.mul_succ] at this
    omega
  · induction k generalizing x with
    | zero =>
      have : x = 0 := by simpa using hx
      simp [this,wt]
    | succ k ih =>
      rw [pow_succ] at hx
      rw [Nat.succ_add, pow_succ', mul_assoc, wt, wt, Nat.add_mul_div_left _ _ (by decide : 0<3),
        ih (by omega : x/3 < 3^k), Nat.add_mul_mod_self_left, add_assoc]

theorem cut {z k l : ℕ} (hz : z < 3^(k+l)) :
    ∃ x y, x < 3^k ∧ y < 3^l ∧ z=x+3^k*y ∧ wt (k+l) z = wt k x + wt l y := by
  rw [pow_add,mul_comm] at hz
  have hp : 0 < 3^k := by positivity
  have hx := Nat.mod_lt z hp
  have hy := (Nat.div_lt_iff_lt_mul hp).mpr hz
  exact ⟨_,_,hx,hy,(Nat.mod_add_div z _).symm,by
    simpa only [Nat.mod_add_div] using (cat hx hy).2⟩

theorem shifted_cross {n k l x y : ℕ} (hx : x < 3^k) (hy : y < 3^l) (j : ℕ) :
    wt n (3^j * (2*x*y)) ≤ 2 * wt k x * wt l y :=
  (wt_move j n _).trans (wt_cross _ _ _ _ _ hx hy)

/-- The lowest 2k positions only see A² and 2AB. -/
theorem lower {k n A B y : ℕ} (ha : A < 3^k) (hb : B < 3^k)
    (hk : 2*k ≤ n) (he : ∃ z, y = A + 3^k*B + 3^(2*k)*z) :
    wt n (y^2) + 2*k ≤ n + wt k A * (wt k A + 1) + 2*wt k A*wt k B := by
  obtain ⟨z,rfl⟩ := he
  let v := B^2 + 2*(A+3^k*B)*z + 3^(2*k)*z^2
  have eq : (A + 3^k*B + 3^(2*k)*z)^2 = A^2 + 3^k*(2*A*B) + 3^(2*k)*v := by
    unfold v
    rw [mul_comm 2 k,pow_mul]
    ring
  have hu : wt n (3^(2*k)*v) ≤ n-2*k := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [wt_shift, Nat.add_sub_cancel_left]
    exact wt_le _ _
  rw [eq]
  have h1 := wt_add n (A^2 + 3^k*(2*A*B)) (3^(2*k)*v)
  have h2 := wt_add n (A^2) (3^k*(2*A*B))
  have h3 := wt_sq n k A ha
  have h4 := shifted_cross (n:=n) ha hb k
  omega

/-- Below D and C the discarded part is smaller than three times
the square of the place value of D. This pays for the incoming carry. -/
theorem upper {k l s n C D U y : ℕ} (hc : C < 3^l) (hd : D < 3^k)
    (hu : U < 3^(2*k)) (hs : s = 2*k+l) (hl : k ≤ l)
    (he : y = U + 3^(2*k)*C + 3^s*D) :
    wt n (y^2) ≤ 2*s + 1 + wt k D * (wt k D + 1) + 2*wt k D*wt l C := by
  let r := U+3^(2*k)*C
  have hr : r < 3^s := hs.symm ▸ (cat hu hc).1
  have hud : D*U < 3^s := by
    have ht := Nat.mul_lt_mul_of_lt_of_lt hd hu
    rw [← pow_add] at ht
    exact ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let z := r^2 + 2*3^s*(D*U)
  have hz : z < 3^(2*s+1) := by
    rw [pow_succ,mul_comm 2 s,pow_mul]
    unfold z
    nlinarith only [Nat.pow_lt_pow_left hr (by decide : 2≠0),
      Nat.mul_lt_mul_of_pos_left hud (show 0<3^s by positivity)]
  have eq : y^2 = z + (3^(2*s)*D^2 + 3^(s+2*k)*(2*D*C)) := by
    rw [he, pow_add, mul_comm 2 s,pow_mul (3:ℕ) s 2]
    unfold z r
    ring
  rw [eq]
  have h1 := wt_add n z (3^(2*s)*D^2 + 3^(s+2*k)*(2*D*C))
  have h2 := wt_add n (3^(2*s)*D^2) (3^(s+2*k)*(2*D*C))
  have h3 := (wt_move (2*s) n _).trans (wt_sq n k D hd)
  have h4 := shifted_cross (n:=n) hd hc (s+2*k)
  have h5 := wt_cap hz n
  omega

/-- The product of the two outer blocks occupies at most 2k+1 positions. -/
theorem middle {k l s n A D V y : ℕ} (ha : A < 3^k) (hd : D < 3^k)
    (hv : V < 3^l) (he : y = A + 3^k*V + 3^s*D) :
    wt n (y^2) + 2*wt k A*wt k D ≤
      2*k + 1 + (wt k A + wt l V + wt k D) * (wt k A + wt l V + wt k D + 1) := by
  have had : 2*A*D < 3^(2*k+1) := by
    rw [pow_succ,mul_comm 2 k,pow_mul]
    nlinarith only [Nat.mul_lt_mul_of_lt_of_lt ha hd, Nat.zero_le ((3^k)^2)]
  have eq : y^2 = 3^s*(2*A*D) +
      (A^2 + 3^(2*k)*V^2 + 3^(2*s)*D^2 + 3^k*(2*A*V) + 3^(s+k)*(2*D*V)) := by
    rw [he,pow_add,mul_comm 2 k,pow_mul,mul_comm 2 s,pow_mul]
    ring
  rw [eq]
  have h1 := (wt_move s n _).trans (wt_cap had n)
  have h2 := wt_sq n k A ha
  have h3 := (wt_move (2*k) n _).trans (wt_sq n l V hv)
  have h4 := (wt_move (2*s) n _).trans (wt_sq n k D hd)
  have h5 := shifted_cross (n:=n) ha hv k
  have h6 := shifted_cross (n:=n) hd hv (s+k)
  refine (Nat.add_le_add_right (wt_add n _ _) _).trans ?_
  have h7 := wt_add n (A^2) (3^(2*k)*V^2)
  have h8 := wt_add n (A^2 + 3^(2*k)*V^2) (3^(2*s)*D^2)
  have h9 := wt_add n (A^2 + 3^(2*k)*V^2 + 3^(2*s)*D^2) (3^k*(2*A*V))
  have h10 := wt_add n (A^2 + 3^(2*k)*V^2 + 3^(2*s)*D^2 + 3^k*(2*A*V)) (3^(s+k)*(2*D*V))
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

end DenseSquare
