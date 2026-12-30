import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace BealGaussianCoordinate

/-- Raising a Gaussian integer with odd real part and even imaginary part
to an odd power multiplies its imaginary part by an odd integer. -/
theorem odd_quotient (w : Zsqrtd (-1)) (hr : Odd w.re) (hi : Even w.im)
    {n : ℕ} (hn : Odd n) : ∃ d : ℤ, Odd d ∧ (w^n).im=w.im*d := by
  obtain ⟨k,rfl⟩ := hn
  induction k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨d,od,id⟩ := ih
    let a := (w^(2*k+1)).re
    refine ⟨d*(w.re*w.re-w.im*w.im)+2*a*w.re, ?_, ?_⟩
    · have e : Even (2*a*w.re) := ⟨a*w.re,by ring⟩
      exact (od.mul ((hr.mul hr).sub_even (hi.mul_right _))).add_even e
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add, pow_two, Zsqrtd.im_mul,
        Zsqrtd.im_mul, Zsqrtd.re_mul, id]
      dsimp only [a]
      ring

/-- Given the Gaussian representation of the primitive square sum,
the even base bounds its own exponent in terms of the rational prime. -/
theorem height (w : Zsqrtd (-1)) (hr : Odd w.re) (hi : Even w.im)
    {q b s n : ℕ} (hn : Odd n) (eb : Even b) (hb : 0 < b)
    (norm : w.re.natAbs^2+w.im.natAbs^2=q) (coord : (w^n).im.natAbs=b^s) :
    2^(2*s)<q := by
  obtain ⟨d,od,h⟩ := odd_quotient w hr hi hn
  rw [h, Int.natAbs_mul] at coord
  have div : 2^s ∣ w.im.natAbs*d.natAbs := coord ▸ pow_dvd_pow_of_dvd eb.two_dvd s
  have cop : (2^s).Coprime d.natAbs := (Nat.prime_two.coprime_iff_not_dvd.mpr
    ((Int.natAbs_odd.mpr od).not_two_dvd_nat)).pow_left s
  have pos : 0 < w.im.natAbs := Nat.pos_of_mul_pos_right (coord ▸ Nat.pow_pos hb)
  have le := Nat.le_of_dvd pos (cop.dvd_of_dvd_mul_right div)
  have rr : 0 < w.re.natAbs := Int.natAbs_pos.mpr (fun z => by simp [z] at hr)
  have sq := Nat.pow_le_pow_left le 2
  rw [← pow_mul, Nat.mul_comm s 2] at sq
  have := Nat.pow_pos (n := 2) rr
  omega

#print axioms height

theorem power_parity (w : Zsqrtd (-1)) (hr : Odd w.re) (hi : Even w.im) (j : ℕ) :
    Odd (w^j).re ∧ Even (w^j).im := by
  induction j with
  | zero => exact ⟨by simp,by simp⟩
  | succ j ih =>
    rw [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    exact ⟨(ih.1.mul hr).add_even (hi.mul_left _), (hi.mul_left _).add (ih.2.mul_right _)⟩

theorem quotient_with_two_part (w : Zsqrtd (-1)) (hr : Odd w.re) (hi : Even w.im)
    {j : ℕ} (hj : Odd j) (e : ℕ) :
    ∃ d : ℤ, Odd d ∧ (w^(2^e*j)).im=2^e*w.im*d := by
  induction e with
  | zero => simpa using odd_quotient w hr hi hj
  | succ e ih =>
    obtain ⟨d,od,eqn⟩ := ih
    let k := 2^e*j
    refine ⟨(w^k).re*d, ((power_parity w hr hi k).1.mul od), ?_⟩
    rw [show 2^(e+1)*j=k*2 by dsimp [k]; rw [pow_succ]; ring,pow_mul,pow_two,Zsqrtd.im_mul]
    change (w^k).re*(w^(2^e*j)).im+(w^(2^e*j)).im*(w^k).re=_
    rw [eqn,pow_succ]
    ring

end BealGaussianCoordinate
