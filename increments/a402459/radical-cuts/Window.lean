import Anti
import Mathlib.Data.Nat.Digits.Lemmas

namespace RadicalCut

/-- Arithmetic inputs used before invoking any trit restrictions. -/
structure Window (L x y : ℕ) : Prop where
  pos : 0<L
  eq : 2*y^2+1 = 2*x^2+3^L
  low : 3^L≤3*x^2
  high : 2*x^2<3^L

def Clean (L X : ℕ) := ∀ s≤L, 2*(X%3^s)<3^s

theorem Window.positive {L x y : ℕ} (hw : Window L x y) :
    0<x ∧ x^2<3^L ∧ 0<y ∧ y^2<3^L ∧ 3≤3^L := by
  have ht : 3≤3^L := by simpa using Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hw.pos
  have hs := hw.low
  have hhx := hw.high
  have he := hw.eq
  constructor
  · by_contra! hh
    rw [show x=0 by omega] at hs
    omega
  refine ⟨by omega,?_,by omega,ht⟩
  by_contra! hh
  rw [show y=0 by omega] at he
  omega

theorem initial_zero {m L x y t : ℕ} (h : Control m L) (hw : Window L x y)
    (ht : 3^t∣x^2) (hl : t≤L) : 2*m*t < (m+2)*L := by
  obtain ⟨_,_,hy,hy',_⟩ := hw.positive
  apply h.tail hw.pos hy hy'
  rw [hw.eq]
  exact dvd_add (dvd_mul_of_dvd_right ht _) (pow_dvd_pow _ hl)

theorem Window.initial {L x y s : ℕ} (hw : Window L x y) (hs : s<L) :
    3^s ≤ x^2 := by
  have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hs
  rw [Nat.succ_eq_add_one,pow_succ] at hh
  have := hw.low
  omega

theorem Window.bottom {L x y : ℕ} (hw : Window L x y) : 3∣x := by
  have sq (z : ℕ) : z^2%3=0 ∨ z^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : z%3=0 ∨ z%3=1 ∨ z%3=2) with h|h|h <;> rw [h] <;> decide
  have h3 := dvd_pow_self 3 hw.pos.ne'
  have := sq x
  have ht := sq y
  have := hw.eq
  exact Nat.prime_three.dvd_of_dvd_pow (by omega : 3 ∣ x^2)

theorem tail {m L x y v : ℕ} (h : Control m L) (hw : Window L x y)
    (hv : 3^v∣x) : 4*m*v < (m+2)*L := by
  have hd : 3^(2*v) ∣ x^2 := by rw [mul_comm 2 v,pow_mul];exact pow_dvd_pow_of_dvd hv _
  have hp := hw.positive.1
  have hl : 2*v≤L := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hh.le
    have := Nat.le_of_dvd (by positivity : 0<x^2) hd
    have := hw.high
    omega
  linarith only [initial_zero h hw hd hl]

theorem one {m L x y s r v : ℕ} (h : Control m L) (hw : Window L x y)
    (hs : s≤L) (hv : 3^v∣x) (hl : 2*(x^2%3^s)<3^s)
    (he : 2*block (x^2) s r+1=3^r) : 2*m*(r+v)<(m+2)*L := by
  obtain ⟨A,B,ha,hb,hB,hc⟩ := one_run he hl
  obtain ⟨hp,hz,_,_,ht⟩ := hw.positive
  simpa using h.gap ha hb hB hs (by decide : 0<2) (by omega) hp hz hc
    (by decide : 2≤3*3^0) hv

theorem zeroes {m L x y s r v : ℕ} (h : Control m L) (hw : Window L x y)
    (hs : s+r≤L) (hv : 3^v∣x) (he : block (x^2) s r=0) :
    (3^(s+r) ∣ x^2 ∧ 2*m*(s+r)<(m+2)*L) ∨ 2*m*(r+v)<(m+2)*L := by
  by_cases hd : 3^(s+r) ∣ x^2
  · exact .inl ⟨hd,initial_zero h hw hd hs⟩
  by_cases hr : r=0
  · subst r
    right
    have := tail h hw hv
    simp only [zero_add]
    linarith only [this,Nat.zero_le (m*v)]
  have ht : s+r<L := by
    by_contra! hn
    have hx := hw.high
    have hd := cut_eq (x^2) s r
    rw [he,show s+r=L by omega,Nat.div_eq_of_lt (by omega : x^2<3^L),mul_zero,mul_zero] at hd
    have hc := hw.initial (by omega : s<L)
    have := Nat.mod_lt (x^2) (by positivity : 0<3^s)
    omega
  obtain ⟨A,B,ha,hb,hB,hc⟩ := zero_run he (hw.initial ht) hd
  obtain ⟨hp,hz,_,_,ht⟩ := hw.positive
  right
  simpa using h.gap ha hb hB (by omega) (by decide : 0<1) (by omega) hp hz hc
    (by decide : 1≤3*3^0) hv

end RadicalCut
