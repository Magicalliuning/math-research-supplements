import GapBound

namespace ChordABC

theorem independent {L : ℕ} {x y z w : ℤ} (hl : 0<L) (hx : Window L x y)
    (hz : Window L z w) (he : x*w-z*y=0) : x=z ∧ y=w := by
  have hT : 3≤(3:ℤ)^L := by
    exact_mod_cast (show 3≤(3:ℕ)^L by simpa using Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl)
  have heq : (x^2-z^2)*(3^L-1)=0 := by
    linear_combination z^2*hx.eq-x^2*hz.eq+2*(x*w+z*y)*he
  have h := (mul_eq_zero.mp heq).resolve_right (by omega)
  have hy : y=w := by nlinarith only [hx.eq,hz.eq,h,hx.pos,hz.pos]
  rw [←hy] at he
  exact ⟨mul_right_cancel₀ (ne_of_gt hx.pos) (sub_eq_zero.mp he),hy⟩

theorem projective (m : ℕ) (hm : 1≤m) :
    ∃ L₀ : ℕ, ∀ L k : ℕ, ∀ x y z w : ℤ, L₀<L → (m+2)*L≤3*k*(m+1) →
    Window L x y → Window L z w → (3:ℤ)^k∣x*w-z*y → x=z ∧ y=w := by
  obtain ⟨C,hC⟩ := determinant m hm
  refine ⟨C,?_⟩
  intro L k x y z w hl hk hx hz hd
  apply independent (by omega) hx hz
  by_contra hn
  obtain ⟨A,B,hA,he,hB,hj,_⟩ := chord (by omega) hx hz hn hd
  have hp : 0 < (3:ℕ)^L := by positivity
  have hJ : (x*w-z*y).natAbs ≤ 2*3^L := by
    by_contra! h
    have hu := Nat.mul_le_mul (show A≤2*3^L by omega) hB.le
    nlinarith only [hu,hj,Nat.pow_lt_pow_left h (by decide : 2≠0)]
  have hr : 3^L*(3^L)^(m+1) ≤ ((3^k)^3)^(m+1) := by
    rw [←pow_succ',←pow_mul,←pow_mul,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    linarith only [hk]
  have hh := Nat.mul_le_mul_left (3^L) (Nat.pow_le_pow_left hJ (m+1))
  rw [mul_pow] at hh
  have hg := hC L k x y z w hl hx hz hn hd
  rw [mul_pow 2] at hg
  linarith only [hg,hh,Nat.mul_le_mul_left (2^(m+1)) hr]

theorem unit_y {L : ℕ} {x y : ℤ} (hl : 0<L) (hx : Window L x y) : ¬ (3:ℤ)∣y := by
  have hh : (3:ℤ)∣3^L := dvd_pow_self _ hl.ne'
  have ht : x^2%3=0 ∨ x^2%3=1 := by
    rw [sq,Int.mul_emod]
    have := Int.emod_nonneg x (show (3:ℤ)≠0 by decide)
    have := Int.emod_lt_of_pos x (show (0:ℤ)<3 by decide)
    interval_cases x%3 <;> decide
  intro hy
  have := dvd_pow hy (by decide : 2≠0)
  have := hx.eq
  omega

theorem split_factor {k : ℕ} {a b : ℤ} (hab : (3:ℤ)^k ∣ a*b)
    (hn : ¬(3:ℤ)∣a+b) : (3:ℤ)^k∣a ∨ (3:ℤ)^k∣b := by
  have h : 3^k ∣ a.natAbs*b.natAbs := by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hab
  by_cases ha : (3:ℤ)∣a
  · have hb : ¬3 ∣ b.natAbs := by
      intro h0
      have h1 : (3:ℤ)∣b := Int.natAbs_dvd_natAbs.mp (by simpa using h0)
      exact hn (dvd_add ha h1)
    have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr hb).pow_left k).dvd_of_dvd_mul_right h
    exact .inl (Int.natAbs_dvd_natAbs.mp (by simpa using hc))
  · have ha' : ¬3 ∣ a.natAbs := by
      intro h0
      exact ha (Int.natAbs_dvd_natAbs.mp (by simpa using h0))
    have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr ha').pow_left k).dvd_of_dvd_mul_left h
    exact .inr (Int.natAbs_dvd_natAbs.mp (by simpa using hc))

theorem cancel_dvd {k v : ℕ} {a b : ℤ} (hab : (3:ℤ)^(v+k) ∣ a*b)
    (hn : ¬(3:ℤ)^(v+1)∣a) : (3:ℤ)^k∣b := by
  have aux (d : ℤ) (hd : ¬(3:ℤ)∣d) (h : (3:ℤ)^k∣d*b) : (3:ℤ)^k∣b := by
    have h0 : ¬3∣d.natAbs := by
      intro hf
      exact hd (Int.natAbs_dvd_natAbs.mp (by simpa using hf))
    have h1 : 3^k ∣ d.natAbs*b.natAbs := by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h
    have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr h0).pow_left k).dvd_of_dvd_mul_left h1
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hc)
  induction v generalizing a with
  | zero =>
    simp only [zero_add,pow_one] at hn hab
    exact aux _ hn hab
  | succ v ih =>
    by_cases ha : (3:ℤ)∣a
    · obtain ⟨c,rfl⟩ := ha
      rw [Nat.succ_add,pow_succ' 3 (v+k),mul_assoc] at hab
      obtain ⟨q,hq⟩ := hab
      rw [mul_assoc 3 ((3:ℤ)^(v+k)) q] at hq
      apply ih (a:=c) ⟨q,mul_left_cancel₀ (by decide : (3:ℤ)≠0) hq⟩
      intro hv
      exact hn (by rw [pow_succ' 3 (v+1)];exact mul_dvd_mul_left _ hv)
    · exact aux a ha ((pow_dvd_pow 3 (by omega)).trans hab)

end ChordABC
