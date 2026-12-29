import SquareCut

namespace RadicalCut
open OAI.NumberTheory.ABC ChordABC

theorem valuation_cost {A q d v z : ℕ} (ha : 0<A) (hq : 0<q) (hz : 0<z)
    (hu : radical q≤3*3^d) (hv : 3^v∣z) :
    radical (A*q*z)*3^v ≤ 9*A*(3^d*z) := by
  obtain ⟨b,rfl⟩ := hv
  have hb : 0<b := Nat.pos_of_mul_pos_left hz
  have ht : radical (3^v) ≤ 3 := (radical_pow_le v).trans_eq (radical_prime Nat.prime_three)
  have hm := (radical_mul_le (by positivity : 3^v≠0) hb.ne').trans
    (Nat.mul_le_mul ht (radical_le_self hb))
  have hn := (radical_mul_le (by positivity : A*q≠0) hz.ne').trans
    (Nat.mul_le_mul ((radical_mul_le ha.ne' hq.ne').trans
      (Nat.mul_le_mul (radical_le_self ha) hu)) hm)
  linarith only [Nat.mul_le_mul_right (3^v) hn]

theorem Control.radical_gap {m L A B s r q z d v : ℕ} (h : Control m L)
    (ha : 0<A) (hb : 0<B) (hB : B≤3^s) (hs : s≤L) (hq : 0<q) (hQ : q≤3^L)
    (hz : 0<z) (hZ : z^2<3^L) (hc : Signed A B (s+r) q z)
    (hD : radical q≤3*3^d) (hv : 3^v∣z) :
    2*m*(r+v)<(m+2)*L+2*m*d := by
  have ht := h A B s r q z ha hb hB hs hq hQ hz hZ hc
  have hu := valuation_cost ha hq hz hD hv
  have hl : (3^(r+v))^m < 3^L*(3^d*z)^m := by
    have hh := Nat.mul_lt_mul_of_pos_right ht (by positivity : 0<(3^v)^m)
    rw [←mul_pow, mul_assoc (3^L), ←mul_pow] at hh
    have hi := hh.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu m))
    rw [show 9*3^r*A*3^v=9*A*3^(r+v) by rw [pow_add]; ring, mul_pow (9*A),
      mul_pow (9*A),mul_left_comm (3^L)] at hi
    exact Nat.lt_of_mul_lt_mul_left hi
  have hm := Nat.pow_lt_pow_left hl (by decide : 2≠0)
  have hh : (3^(r+v))^(m*2)<(3^L)^2 * (((3^d)^2*3^L)^m) := by
    rw [mul_pow (3^L),←pow_mul (3^(r+v)) m 2,
      show ((3^d*z)^m)^2=((3^d)^2*z^2)^m by
        rw [←mul_pow,←pow_mul (3^d*z) m 2,←pow_mul (3^d*z) 2 m,mul_comm m 2]] at hm
    exact hm.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hZ.le) _))
  have hf : (3:ℕ)^(2*m*(r+v))<3^((m+2)*L+2*m*d) := by
    rw [show 2*m*(r+v)=(r+v)*(m*2) by ring,
      show (m+2)*L+2*m*d=L*2+(d*2+L)*m by ring,pow_mul,pow_add 3 (L*2),
      pow_mul 3 L,pow_mul 3 (d*2+L),pow_add 3 (d*2),pow_mul 3 d]
    exact hh
  by_contra! hn
  exact hf.not_ge (Nat.pow_le_pow_right (by decide) hn)

theorem Control.gap {m L A B s r q z d v : ℕ} (h : Control m L)
    (ha : 0<A) (hb : 0<B) (hB : B≤3^s) (hs : s≤L) (hq : 0<q) (hQ : q≤3^L)
    (hz : 0<z) (hZ : z^2<3^L) (hc : Signed A B (s+r) q z)
    (hD : q≤3*3^d) (hv : 3^v∣z) :
    2*m*(r+v)<(m+2)*L+2*m*d := by
  exact h.radical_gap ha hb hB hs hq hQ hz hZ hc ((radical_le_self hq).trans hD) hv

theorem Control.tail {m L y k : ℕ} (h : Control m L) (hL : 0<L)
    (hy : 0<y) (hs : y^2<3^L) (hd : 3^k∣2*y^2+1) :
    2*m*k < (m+2)*L := by
  obtain ⟨A,hA⟩ := hd
  have ha : 0<A := Nat.pos_of_mul_pos_left (by rw [←hA];omega : 0<3^k*A)
  have hq : 2≤(3:ℕ)^L := Nat.one_lt_pow hL.ne' (by decide)
  have he : Signed A 1 (0+k) 2 y := Or.inr (by rw [zero_add,hA])
  have hh := h.gap ha (by decide) (by decide : 1≤3^0) (by omega) (by decide : 0<2)
    hq hy hs he (by decide : 2≤3*3^0) (by simp : 3^0∣y)
  simpa using hh

end RadicalCut
