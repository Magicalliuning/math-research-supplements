import Applications

namespace ChordABC

theorem y_sign {L k : ℕ} {x y z w : ℤ} (hl : 0<L) (hx : Window L x y)
    (hz : Window L z w) (hd : (3:ℤ)^k ∣ x-z) :
    (3:ℤ)^k∣y-w ∨ (3:ℤ)^k∣y+w := by
  apply split_factor
  · rw [show (y-w)*(y+w)=(x-z)*(x+z) by linarith only [hx.eq,hz.eq]]
    exact dvd_mul_of_dvd_left hd _
  · have := unit_y hl hx
    omega

theorem root_suffix (m : ℕ) (hm : 1≤m) :
    ∃ C : ℕ, ∀ L k : ℕ, ∀ x y z w : ℤ, C<L → (m+2)*L≤3*k*(m+1) →
      Window L x y → Window L z w → (3:ℤ)^k ∣ x-z → x^2=z^2 ∧ y=w := by
  obtain ⟨C,hC⟩ := projective m hm
  refine ⟨C,?_⟩
  intro L k x y z w hl hk hx hz hd
  rcases y_sign (by omega) hx hz hd with hp|hp
  · have hj : (3:ℤ)^k∣x*w-z*y := by
      rw [show x*w-z*y=(x-z)*w-z*(y-w) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hp _)
    obtain ⟨rfl,rfl⟩ := hC L k x y z w hl hk hx hz hj
    exact ⟨rfl,rfl⟩
  · have hj : (3:ℤ)^k∣x*w-(-z)*y := by
      rw [show x*w-(-z)*y=(x-z)*w+z*(y+w) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hp _)
    have hv := hC L k x y (-z) w hl hk hx (opposite hz) hj
    exact ⟨by rw [hv.1,neg_sq],hv.2⟩

/-- Archimedean saving when the unshifted squares agree at the high end. -/
theorem small_det {L : ℕ} {x y z w : ℤ}
    (hx : Window L x y) (hz : Window L z w) (hp : 0<x) (hp' : 0<z)
    (hl : 3^L≤3*x^2) (hl' : 3^L≤3*z^2) :
    (x*w-z*y).natAbs ≤ (x^2-z^2).natAbs := by
  have hR : 0≤y^2-x^2 := by
    have : 0 < (3:ℤ)^L := by positivity
    have := hx.eq
    omega
  have h1 : x≤y := by nlinarith only [hR,hx.pos,hp]
  have h2 : z≤w := by nlinarith only [hz.eq,hx.eq,hR,hz.pos,hp']
  have h3 : 3^L≤3*x*z := by
    rcases le_total x z with h|h
    · linarith only [hl,mul_le_mul_of_nonneg_left h hp.le]
    · linarith only [hl',mul_le_mul_of_nonneg_left h hp'.le]
  have hh : y^2-x^2 ≤ x*w+z*y := by
    linarith only [h3,hx.eq,mul_le_mul_of_nonneg_left h2 hp.le,
      mul_le_mul_of_nonneg_left h1 hp'.le,mul_pos hp hp']
  have ht : (x*w-z*y)*(x*w+z*y)=(y^2-x^2)*(x^2-z^2) := by
    have h : w^2-z^2=y^2-x^2 := by linarith only [hx.eq,hz.eq]
    linarith only [congrArg (fun t => x^2*t) h]
  have hpos : 0<x*w+z*y := add_pos (mul_pos hp hz.pos) (mul_pos hp' hx.pos)
  have he := congrArg (fun t : ℤ => |t|) ht
  change |(x*w-z*y)*(x*w+z*y)|=|(y^2-x^2)*(x^2-z^2)| at he
  rw [abs_mul,abs_mul, abs_of_pos hpos,abs_of_nonneg hR] at he
  zify
  apply le_of_mul_le_mul_right _ hpos
  rw [he,mul_comm]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem trade (m : ℕ) (hm : 1≤m) :
    ∃ C : ℕ, ∀ L k j : ℕ, ∀ x y z w : ℤ, C<L → Window L x y → Window L z w →
      0<x → 0<z → 3^L≤3*x^2 → 3^L≤3*z^2 →
      (3:ℤ)^k ∣ (y-x)-(w-z) → (x^2-z^2).natAbs ≤ 3^j →
      L+j*(m+1) ≤ 3*k*(m+1) → x=z ∧ y=w := by
  obtain ⟨C,hC⟩ := determinant m hm
  refine ⟨C,?_⟩
  intro L k j x y z w hl hx hz hp hp' h₁ h₂ hd hr hh
  apply independent (by omega) hx hz
  by_contra hn
  have hv := hC L k x y z w hl hx hz hn (factor_to_det (by omega) hx hz hd)
  have hs := (small_det hx hz hp hp' h₁ h₂).trans hr
  have hlt : 3^L*(3^j)^(m+1) ≤ ((3^k)^3)^(m+1) := by
    rw [←pow_mul,←pow_add,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [hh])
  exact hv.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs (m+1))).trans
    (hlt.trans (Nat.pow_le_pow_left (by omega : (3^k)^3≤2*(3^k)^3) (m+1))))

end ChordABC
