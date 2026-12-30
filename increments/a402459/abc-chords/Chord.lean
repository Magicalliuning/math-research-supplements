import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two equal-length windows and their determinant. Liuning Peng with OpenAI Codex. -/
namespace ChordABC

structure Window (L : ℕ) (x y : ℤ) : Prop where
  pos : 0<y
  lt : y^2 < 3^L
  eq : 2*y^2+1=2*x^2+3^L

theorem sq4 (a : ℤ) : a^2%4=0 ∨ a^2%4=1 := by
  rw [sq,Int.mul_emod]
  have := Int.emod_nonneg a (show (4:ℤ)≠0 by decide)
  have := Int.emod_lt_of_pos a (show (0:ℤ)<4 by decide)
  interval_cases a%4 <;> decide

theorem chord {L k : ℕ} {x y z w : ℤ} (hl : 0<L) (hx : Window L x y)
    (hz : Window L z w) (hn : x*w-z*y≠0) (hd : (3:ℤ)^k ∣ x*w-z*y) :
    ∃ A B : ℕ, 1<A ∧ B+1=A+3^L ∧ B<2*3^L ∧ A*B=(x*w-z*y).natAbs^2 ∧ 3^k ∣ (x*w-z*y).natAbs := by
  let R := y^2-x^2
  let P := y*w-x*z
  let J := x*w-z*y
  have he : 2*R+1=(3:ℤ)^L := by unfold R;linarith only [hx.eq]
  have he' : w^2-z^2=R := by linarith only [hz.eq,he]
  have hT : 3≤(3:ℤ)^L := by
    exact_mod_cast (show 3≤(3:ℕ)^L by simpa using Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl)
  have hR : 0<R := by omega
  have hid : P^2-R^2=J^2 := by
    unfold P J
    have h : R=y^2-x^2 := rfl
    calc
      _ = (y*w-x*z)^2-(y^2-x^2)*(w^2-z^2) := by rw [he',←h,sq R]
      _ = _ := by ring
  have hp : 0<P := by
    have h1 : (x*z)^2<(y*w)^2 := by
      rw [mul_pow,mul_pow]
      have hx' : x^2<y^2 := by unfold R at hR;omega
      have hz' : z^2<w^2 := by omega
      have hw : 0<w^2 := lt_of_le_of_lt (sq_nonneg z) hz'
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz'.le (sq_nonneg x))
        (mul_lt_mul_of_pos_right hx' hw)
    have := mul_pos hx.pos hz.pos
    unfold P
    nlinarith only [h1,this]
  have ha : 0<P-R := by
    have hJ : 0<J^2 := sq_pos_of_ne_zero hn
    nlinarith only [hid,hp,hR,hJ]
  have hsq : (x-z)^2-(y-w)^2=2*(P-R) := by
    unfold P R
    unfold R at he'
    linarith only [he']
  have h1 : 1<P-R := by
    have := sq4 (x-z)
    have := sq4 (y-w)
    omega
  have hb : P+R<2*(3:ℤ)^L := by
    have hsq' : 2*(P+R)=(y+w)^2-(x+z)^2 := by linarith only [hsq,hx.eq,hz.eq,he]
    linarith only [hsq',hx.lt,hz.lt,sq_nonneg (y-w),sq_nonneg (x+z)]
  refine ⟨(P-R).toNat,(P+R).toNat,by omega,?_,?_,?_,?_⟩
  · have hh : P+R+1=P-R+(3:ℤ)^L := by omega
    zify
    rw [Int.toNat_of_nonneg (by omega : 0≤P+R), Int.toNat_of_nonneg ha.le]
    exact hh
  · zify
    rw [Int.toNat_of_nonneg (by omega : 0≤P+R)]
    exact hb
  · zify
    rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg (by omega : 0≤P+R),
      sq_abs]
    linarith only [hid]
  · simpa [J] using Int.natAbs_dvd_natAbs.mpr hd

theorem split_three {A B L k : ℕ} (hl : 0<L) (he : B+1=A+3^L)
    (hd : (3^k)^2 ∣ A*B) : (3^k)^2∣A ∨ (3^k)^2∣B := by
  have h3 : 3∣3^L := dvd_pow_self 3 hl.ne'
  by_cases ha : 3∣A
  · have hb : ¬3∣B := by omega
    exact Or.inl (((Nat.prime_three.coprime_iff_not_dvd.mpr hb).pow_left k).pow_left 2
      |>.dvd_of_dvd_mul_right hd)
  · exact Or.inr (((Nat.prime_three.coprime_iff_not_dvd.mpr ha).pow_left k).pow_left 2
      |>.dvd_of_dvd_mul_left hd)

end ChordABC
