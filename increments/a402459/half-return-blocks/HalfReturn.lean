import Arithmetic

namespace HalfRepeat

/-- This includes both choices of the normalized factor returning at half length. -/
def Returns (n x y : ℕ) : Prop :=
    (y-x)/Nat.gcd x y ∣ 3^n-1 ∨ (y+x)/Nat.gcd x y ∣ 3^n-1

theorem factor_bound {n x y p q w j l i s : ℕ}
    (hn : 0<n) (hh : Sides x y p q) (he : 2*y^2+1=2*x^2+(3^n)^2)
    (hx : 2*x^2<(3^n)^2) (hw : 0<w) (h3 : ¬3∣w) (hj : p*j+w=w*3^n)
    (hd : Legal n (x^2)) (hl : 0<l) (hi : i<s) (hs : s+l≤2*n)
    (heq : chunk (x^2) i l = chunk (x^2) s l) :
    3^l < 2048^3 * w^12 := by
  obtain ⟨D,a,b,h,hD,_⟩ := one_coord hn hh he hx hw h3 hj
  have h1 := repeat_bound h hd hl hi hs heq
  have h2 : D^2 ≤ (16*(w:ℤ)^2)^2 := pow_le_pow_left₀ h.pos.le hD 2
  have h3 := pow_le_pow_left₀ (by positivity : 0≤8*D^2)
    (mul_le_mul_of_nonneg_left h2 (by decide : (0:ℤ)≤8)) 3
  have hf : (3:ℤ)^l < 2048^3 * (w:ℤ)^12 :=
    h1.trans_le (h3.trans_eq (by ring))
  exact_mod_cast hf

theorem gcd_chart {n x y : ℕ} (hn : 0<n)
    (he : 2*y^2+1=2*x^2+(3^n)^2) (hr : Returns n x y) :
    0<Nat.gcd x y ∧ ¬3∣Nat.gcd x y ∧
    ∃ p q j, Sides x y p q ∧ p*j+Nat.gcd x y=Nat.gcd x y*3^n := by
  have ht : 1<3^n := Nat.one_lt_pow hn.ne' (by decide)
  have hy : x<y := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  let g := Nat.gcd x y
  have hd : g∣x := Nat.gcd_dvd_left _ _
  have hb : g∣y := Nat.gcd_dvd_right _ _
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h3 : ¬3∣g := by
    intro h
    have h1 := dvd_pow (h.trans hd) (by decide : 2≠0)
    have h2 := dvd_pow (h.trans hb) (by decide : 2≠0)
    have h3 := dvd_pow (dvd_pow_self 3 hn.ne') (by decide : 2≠0)
    omega
  refine ⟨hg,h3,?_⟩
  have aux (p : ℕ) (hp : g∣p) (h : p/g∣3^n-1) : ∃ j, p*j+g=g*3^n := by
    obtain ⟨j,hj⟩ := h
    refine ⟨j,?_⟩
    have hk : p/g*j+1=3^n := by omega
    rw [←hk, mul_add,mul_one, ←mul_assoc,Nat.mul_div_cancel' hp]
  rcases hr with hr|hr
  · obtain ⟨j,hj⟩ := aux (y-x) (Nat.dvd_sub hb hd) hr
    exact ⟨y-x,y+x,j,Or.inl ⟨by omega,rfl⟩,hj⟩
  · obtain ⟨j,hj⟩ := aux (y+x) (dvd_add hb hd) hr
    exact ⟨y+x,y-x,j,Or.inr ⟨by omega,rfl⟩,hj⟩

theorem finite_scale {n x y l i s : ℕ} (hn : 0<n)
    (he : 2*y^2+1=2*x^2+(3^n)^2) (hx : 2*x^2<(3^n)^2)
    (hr : Returns n x y) (hd : Legal n (x^2))
    (hl : 0<l) (hi : i<s) (hs : s+l≤2*n)
    (heq : chunk (x^2) i l = chunk (x^2) s l) :
    3^l < 2048^3 * (Nat.gcd x y)^12 := by
  obtain ⟨hg,h3,p,q,j,hpq,hj⟩ := gcd_chart hn he hr
  exact factor_bound hn hpq he hx hg h3 hj hd hl hi hs heq

end HalfRepeat
