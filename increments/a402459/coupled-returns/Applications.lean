import Joint
import Macroscopic

namespace HalfRepeat
open TernaryGap

theorem factor_width {x y n t p q w j : ℕ} {E r : ℤ}
    (hn : 3≤n) (ht : 0<t) (hp : Sides x y p q)
    (hw : SFAWindow (2*n) x y) (hc : Legal n (x^2))
    (hpos : 0<w) (h3 : ¬3∣w) (hj : p*j+w=w*3^n) (hr : Near y t E r) :
    2*t≤n ∧ (3:ℕ)^(min n (3*t))<3^t*(16*w^2) ∧
      3^t<16*w^2 ∧ (3*t≤n → 3^t<4*w) := by
  obtain ⟨he,hx,hlo⟩ := hw
  rw [mul_comm 2 n,pow_mul] at he hx hlo
  obtain ⟨D,a,b,hf,hd,hy⟩ := one_coord (by omega) hp he hx hpos h3 hj
  have hy' : 1<y := by
    have hh : 3≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤n)
    by_contra! hh'
    nlinarith
  have hyh : y<3^n := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hm := near_precision ht hr hy' hyh
  have hb := joint_gap hf hn ht hlo he hc hy hr
  have hu : (3:ℕ)^(min n (3*t))<3^t*(16*w^2) := by
    exact_mod_cast hb.trans_le (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℤ)≤3^t))
  refine ⟨hm,hu,?_,?_⟩
  · have hh := (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : t+t≤min n (3*t))).trans_lt hu
    rw [pow_add] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  · intro h
    rw [min_eq_right h,show 3*t=t+t*2 by omega,pow_add,pow_mul] at hu
    have := Nat.lt_of_mul_lt_mul_left hu
    nlinarith

theorem gcd_width {x y n t : ℕ} {E r : ℤ}
    (hn : 3≤n) (ht : 0<t) (hw : SFAWindow (2*n) x y) (hc : Legal n (x^2))
    (hs : Returns n x y) (hr : Near y t E r) :
    2*t≤n ∧ (3:ℕ)^(min n (3*t))<3^t*(16*(Nat.gcd x y)^2) ∧
      3^t<16*(Nat.gcd x y)^2 ∧ (3*t≤n → 3^t<4*Nat.gcd x y) := by
  have he := hw.1
  rw [mul_comm 2 n,pow_mul] at he
  obtain ⟨hg,h3,p,q,j,hpq,hj⟩ := gcd_chart (by omega) he hs
  exact factor_width hn ht hpq hw hc hg h3 hj hr

theorem word_width {w : List ℕ} {x y n t : ℕ} {E r : ℤ}
    (hlen : w.length=2*n) (hn : 3≤n) (ht : 0<t)
    (htop : w.getLast?=some 1) (hd : ∀ d∈w,d≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (hs : Returns n x y) (hr : Near y t E r) :
    3^t<16*(Nat.gcd x y)^2 ∧ (3*t≤n → 3^t<4*Nat.gcd x y) := by
  obtain ⟨hw,hc⟩ := from_word hlen htop hd hx hy
  exact (gcd_width hn ht hw hc hs hr).2.2

theorem vanishing (K : ℕ) (hK : 0<K) :
    ∃ C : ℕ, ∀ n x y t : ℕ, C<2*n → SFAWindow (2*n) x y →
      Legal n (x^2) → Returns n x y → 2*n≤t*K → ∀ E r : ℤ, ¬Near y t E r := by
  obtain ⟨C,hC⟩ := ((A402459ABC.a402459_exp_gcd_finite K (16^K) hK).image Prod.fst).bddAbove
  refine ⟨max C 5,?_⟩
  intro n x y t hl hw hc hs hk E r hr
  have ht : 0<t := by
    by_contra! h
    rw [show t=0 by omega,zero_mul] at hk
    omega
  have hd := (gcd_width (by omega) ht hw hc hs hr).2.2.1
  have hu := Nat.pow_le_pow_left hd.le K
  rw [mul_pow,←pow_mul 3,←pow_mul (Nat.gcd x y)] at hu
  have hh := (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk).trans hu
  exact (show C<2*n by omega).not_ge (hC ⟨(2*n,x,y),⟨hw,hh⟩,rfl⟩)

end HalfRepeat
