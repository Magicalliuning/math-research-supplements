import Opposite

namespace HalfRepeat

theorem factor_anti {n x y p q w j l i s : ℕ} (hn : 3≤n) (hh : Sides x y p q)
    (he : 2*y^2+1=2*x^2+(3^n)^2) (hx : 2*x^2<(3^n)^2)
    (hlo : (3^n)^2≤3*x^2)
    (hw : 0<w) (h3 : ¬3∣w) (hj : p*j+w=w*3^n)
    (hd : Legal n (x^2)) (hl : 0<l) (hi : i<s) (hs : s+l≤2*n)
    (eq : Mirror (x^2) i s l) :
    3^l < 4352^3 * w^12 := by
  obtain ⟨D,a,b,h,hD,hy⟩ := one_coord (by omega) hh he hx hw h3 hj
  have h1 := anti_bound h hn hlo ⟨y,hy.symm⟩ hd hl hi hs eq
  have h2 : D^2 ≤ (16*(w:ℤ)^2)^2 := pow_le_pow_left₀ h.pos.le hD 2
  have h3 := pow_le_pow_left₀ (by positivity : 0≤17*D^2)
    (mul_le_mul_of_nonneg_left h2 (by decide : (0:ℤ)≤17)) 3
  have hf : (3:ℤ)^l < 4352^3 * (w:ℤ)^12 :=
    h1.trans_le (h3.trans_eq (by ring))
  exact_mod_cast hf

def Aligned (X i j r : ℕ) : Prop :=
  chunk X i r=chunk X j r ∨ Mirror X i j r

/-- The multiplier w need not be the gcd. -/
theorem signed_scale {n x y p q w l i s : ℕ} (hn : 3≤n) (hh : Sides x y p q)
    (he : 2*y^2+1=2*x^2+(3^n)^2) (hx : 2*x^2<(3^n)^2)
    (hlo : (3^n)^2≤3*x^2)
    (hw : 0<w) (h3 : ¬3∣w) (hp : p∣w*(3^n-1))
    (hd : Legal n (x^2)) (hl : 0<l) (hi : i<s) (hs : s+l≤2*n)
    (eq : Aligned (x^2) i s l) :
    3^l < 4352^3 * w^12 := by
  obtain ⟨j,hj⟩ := hp
  have ht : 0<3^n := by positivity
  have hc : p*j+w=w*3^n := by
    rw [Nat.mul_sub,Nat.mul_one] at hj
    have := Nat.le_mul_of_pos_right w ht
    omega
  rcases eq with h|h
  · exact (factor_bound (by omega) hh he hx hw h3 hc hd hl hi hs h).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  · exact factor_anti hn hh he hx hlo hw h3 hc hd hl hi hs h

theorem gcd_bound {n x y l i s : ℕ} (hn : 3≤n)
    (he : 2*y^2+1=2*x^2+(3^n)^2) (hx : 2*x^2<(3^n)^2)
    (hlo : (3^n)^2≤3*x^2)
    (hr : Returns n x y) (hd : Legal n (x^2))
    (hl : 0<l) (hi : i<s) (hs : s+l≤2*n) (eq : Aligned (x^2) i s l) :
    3^l < 4352^3 * (Nat.gcd x y)^12 := by
  obtain ⟨hg,h3,p,q,j,hpq,hj⟩ := gcd_chart (by omega) he hr
  have ht : p∣Nat.gcd x y*(3^n-1) := by
    exact ⟨j,by rw [Nat.mul_sub,Nat.mul_one];omega⟩
  exact signed_scale hn hpq he hx hlo hg h3 ht hd hl hi hs eq

end HalfRepeat
