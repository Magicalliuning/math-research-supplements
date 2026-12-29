import FourBlocks

namespace DenseSquare

theorem budgets {H k y : ℕ} (hy : y < 3^H) (hk : 4*k ≤ H) :
    ∃ a b c d : ℕ, wt H y = a+b+c+d ∧
      wt (2*H) (y^2) + 2*k ≤ 2*H + a*(a+1) + 2*a*b ∧
      wt (2*H) (y^2) + 2*k ≤ 2*H + 1 + d*(d+1) + 2*d*c ∧
      wt (2*H) (y^2) + 2*a*d ≤ 2*k+1 + wt H y * (wt H y + 1) := by
  let l := H - 3*k
  have hl : k ≤ l := by omega
  have hh : H = (k+k+l)+k := by omega
  obtain ⟨R,D,hr,hd,er,wr⟩ := cut (k:=k+k+l) (l:=k) (z:=y) (by rwa [← hh])
  obtain ⟨U,C,hu,hc,eu,wu⟩ := cut hr
  obtain ⟨A,B,ha,hb,ev,wv⟩ := cut hu
  have hw : wt H y = wt k A + wt k B + wt l C + wt k D := by rw [hh,wr,wu,wv]
  refine ⟨_,_,_,_,hw,?_,?_,?_⟩
  · refine lower ha hb (by omega) ⟨C + 3^l*D,?_⟩
    rw [er,eu,ev,show 2*k=k+k by omega,pow_add (3:ℕ) (k+k) l]
    ring
  · have he : y = U+3^(2*k)*C + 3^(k+k+l)*D := by rw [er,eu,two_mul]
    have h := upper (n:=2*H) hc hd (k:=k) (by rwa [two_mul] : U < 3^(2*k))
      (by omega : k+k+l=2*k+l) hl he
    omega
  · have he : y = A + 3^k*(B+3^k*C) + 3^(k+k+l)*D := by
      rw [er,eu,ev,pow_add (3:ℕ) k k]; ring
    have h := middle (n:=2*H) ha hd (cat hb hc).1 he
    rw [(cat hb hc).2,← add_assoc] at h
    rw [hw]; exact h

/-- Multiply the two end estimates by the opposite outer weights.
The middle estimate bounds the product of the outer weights from above. -/
theorem optimize {a b c d t m : ℕ} (ht : t = a+b+c+d)
    (hl : m ≤ a*(a+1)+2*a*b) (hr : m ≤ d*(d+1)+2*d*c)
    (hm : 3*m+2*a*d ≤ (t+1)^2) :
    4*m*(t+1)^2 + m^2 ≤ ((t+1)^2)^2 := by
  by_cases h : m=0
  · subst m; simp
  have ha : 0 < a := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hl; omega
  have hd : 0 < d := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hr; omega
  let p := a*d
  have h1 : (a+d)*(m+p) ≤ 2*p*(t+1) := by
    rw [ht]
    unfold p
    linarith only [Nat.mul_le_mul_left d hl,Nat.mul_le_mul_left a hr]
  have h2 : 4*p ≤ (a+d)^2 := by
    unfold p
    nlinarith only [sq_nonneg ((a:ℤ)-d)]
  have h3 : (m+p)^2 ≤ p*(t+1)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by unfold p; positivity : 0<4*p)
    have he := Nat.pow_le_pow_left h1 2
    linarith only [he,Nat.mul_le_mul_right ((m+p)^2) h2]
  have h4 : 3*m+2*p ≤ (t+1)^2 := by unfold p; linarith only [hm]
  have h5 : m+2*p ≤ (t+1)^2 := by omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h5
  have hf := Nat.mul_le_mul_right v h4
  rw [hv] at hf h3 ⊢
  linarith only [hf,h3]

/-- The bound applies to the weight of any square, even with some zeros. -/
theorem square_profile {H k y W m : ℕ} (hy : y < 3^H) (hk : 4*k ≤ H)
    (hW : W ≤ wt (2*H) (y^2)) (h : m = W + 2*k - (2*H+1)) :
    4*m*(wt H y+1)^2 + m^2 ≤ ((wt H y+1)^2)^2 := by
  obtain ⟨a,b,c,d,ht,hl,hr,hc⟩ := budgets hy hk
  by_cases hz : m=0
  · simp [hz]
  apply optimize ht (by omega) (by omega)
  have hw := wt_le (2*H) (y^2)
  have ha : 3*m + 2*a*d ≤ wt H y * (wt H y + 1) := by omega
  nlinarith

theorem rational_bound {u m : ℕ} (h : 4*m*u + m^2 ≤ u^2) :
    72*m ≤ 17*u := by
  by_contra! hh
  have ht := Nat.mul_lt_mul_of_pos_right hh (show 0<m by omega)
  have hs := Nat.mul_le_mul_right u hh.le
  linarith only [h,ht,hs,Nat.zero_le (m^2)]

def demand (L : ℕ) : ℕ := L + 2*((L+1)/2/4) - (2*((L+1)/2)+1)

def support (L y : ℕ) : ℕ := wt ((L+1)/2) y

/-- An integer form of the coefficient (2 + sqrt 5) / 4. -/
theorem dense {L y : ℕ} (hy : y^2 < 3^L) (hw : wt L (y^2) = L) :
    4*demand L*(support L y + 1)^2 + demand L ^ 2 ≤ ((support L y + 1)^2)^2 ∧
    18*L ≤ 17*(support L y + 1)^2 + 234 := by
  let H := (L+1)/2
  have hl : L ≤ 2*H := by omega
  have hb : y < 3^H := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    rw [← pow_mul, mul_comm H 2] at hs
    have := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hl
    omega
  have hm := square_profile (H:=H) (k:=H/4) (m:=demand L) hb (by omega)
    (show L ≤ wt (2*H) (y^2) by have := wt_mono hl (y^2); omega) rfl
  refine ⟨hm,?_⟩
  have hv := rational_bound hm
  have hd : L ≤ 4*demand L + 13 := by unfold demand; omega
  change 18*L ≤ 17*(wt H y + 1)^2 + 234
  omega

end DenseSquare
